/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Protocol.GrandProduct
public import LeanVmSecurity.Compiled.Presentation
meta import LeanVmSecurity.Protocol.GrandProduct
meta import LeanVmSecurity.Compiled.Presentation

/-! The first quartic bus round of the honest Rust proof recorded in
`LeanVmSecurity/Wire/TRANSCRIPT.json`, including its incoming equality coordinate,
layer batching, transmitted tail, reconstructed constant, and descendant check. -/

@[expose] public section

namespace LeanVmSecurityTests.Bus

open LeanVmSecurity.Field LeanVmSecurity.Protocol LeanVmSecurity.Compiled

/-- Polynomial-basis scalar limbs from the production transcript. -/
def scalar (a b c : ℕ) : E := E.ofLimbs (K.ofBits a) (K.ofBits b) (K.ofBits c)

/-- The incoming equality coordinate sampled by the root-most binary layer. -/
def point : E := scalar 14748039354193217651 14096836866787940724 17796169136254901656

/-- The fresh combiner of the first radix-four layer. -/
def combiner : E := scalar 604376537893616549 4203261405190568540 10564851188321703232

/-- The root-most binary layer's tree-major child evaluations. -/
def previousChildren : Fin 3 → Fin 2 → E := ![
  ![scalar 6065032074813532941 2795972682523772517 8837781625916959175, scalar 3032531424460067801 2423045895656182494 205786017910868996],
  ![scalar 2743857353537527784 1437039955048843353 3519432085567865400, scalar 16620622341559274507 3154400016713701646 8173069593199866542],
  ![scalar 1 0 0, scalar 1 0 0]]

/-- The incoming claim formed from the previous child interpolation and fresh combiner. -/
def current : E := GrandProduct.batch combiner
  (fun side ↦ (1 - point) * previousChildren side 0 + point * previousChildren side 1)

/-- The four positive-degree coefficients absorbed for the first quartic round. -/
def tail : GrandProduct.Message 4 := ![
  scalar 10238680645717873422 9961962386779136264 16603977914812633793,
  scalar 1746237658960923541 17406086432425309840 9866580868888704764,
  scalar 1447191947194844164 9289212894552032121 1553051527899157198,
  scalar 9831897640319758383 4602816581619622075 280642718712155304]

/-- The next normalized coordinate sampled after the four coefficient absorptions. -/
def challenge : E := scalar 17510959793584067091 12805407416189895834 15658920792902400798

/-- Child evaluations checked against the updated cofactor claim. -/
def children : Fin 3 → Fin 4 → E := ![
  ![scalar 2791295482952335333 15735527765312095208 14483845249954142635, scalar 7203545658740183143 14837391458231979732 15501191629324887151, scalar 1346118250439489249 6928525424200758345 1398380240175887056, scalar 17473482793305908265 950158368622528201 4845348586452178214],
  ![scalar 13501479521226281577 17773933600841407392 7403339151656385466, scalar 7203545658740183143 14837391458231979732 15501191629324887151, scalar 1346118250439489249 6928525424200758345 1398380240175887056, scalar 17473482793305908265 950158368622528201 4845348586452178214],
  ![scalar 1 0 0, scalar 1 0 0, scalar 1 0 0, scalar 1 0 0]]

#guard GrandProduct.decode 4 point current tail 0 =
  scalar 6295239681373541970 8203674192404997751 5993275761274839166
#guard GrandProduct.check 4 point current tail
#guard GrandProduct.evaluate 4 point current tail challenge =
  GrandProduct.batch combiner (fun side ↦ ∏ child : Fin 4, children side child)
#guard (fieldEvents tail).length = 4

end LeanVmSecurityTests.Bus
