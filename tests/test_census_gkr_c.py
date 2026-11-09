"""Regression cases for generated-C loop boundaries and function extraction."""
import importlib.util
from pathlib import Path
import unittest

SPEC = importlib.util.spec_from_file_location('census', Path(__file__).resolve().parents[1] / 'scripts/census-gkr-c.py')
CENSUS = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CENSUS)


class LoopSites(unittest.TestCase):
    """Exit-only allocation sites must never be reported as per-iteration sites."""
    def test_exit_branch(self):
        result = CENSUS.Flow('''{ _start: { if (n == 0) {
          x = lean_alloc_ctor(0, 0, 24); return x;
        } else { x = lean_box_uint64(n); n--; goto _start; } } }''').analyze()
        self.assertEqual(result['loops']['alloc_ctor'], 0)
        self.assertEqual(result['total']['alloc_ctor'], 1)
        self.assertEqual(result['loops']['box_uint64'], 1)

    def test_forward_join(self):
        result = CENSUS.Flow('''{ if (flag) { goto join; } else { x = lean_alloc_ctor(0,0,24); }
          join: return x; }''').analyze()
        self.assertEqual(sum(result['loops'].values()), 0)
        self.assertEqual(result['total']['alloc_ctor'], 1)

    def test_switch_backedge(self):
        result = CENSUS.Flow('''{ start: switch (tag) {
          case 0: { x = lean_apply_1(f, x); goto start; }
          default: { return lean_alloc_ctor(0,0,24); } } }''').analyze()
        self.assertEqual(result['loops']['apply'], 1)
        self.assertEqual(result['loops']['alloc_ctor'], 0)

    def test_native_loop_and_statement_expression(self):
        result = CENSUS.Flow('''{ for (i=0; i<n; i++) {
          x = ({ int k; k=1; lean_array_get(a, k); });
          if (done) { break; } }
          return lean_box_uint64(0); }''').analyze()
        self.assertEqual(result['loops']['boxed_array'], 1)
        self.assertEqual(result['loops']['box_uint64'], 0)

    def test_balanced_functions(self):
        source = '''LEAN_EXPORT int f(int a){return ({int b; b=1; b;});}
LEAN_EXPORT int g(int a){start: if(a){goto start;}else{return a;}}'''
        self.assertEqual([n for n,_,_ in CENSUS.functions(source)], ['f','g'])


if __name__ == '__main__': unittest.main()
