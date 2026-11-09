"""GDB entry/return instruction counters for checked production drivers."""
# Copyright (c) 2026 zkSecurity. Apache-2.0.
import gdb, ctypes, os, struct, json
libc = ctypes.CDLL(None, use_errno=True)
counters = {}
results = {}
errors = []
config = json.load(open(os.environ['ROUNDS_GDB_CONFIG']))

def count():
    """Read instructions, time enabled and time running for the inferior thread."""
    tid = gdb.selected_thread().ptid[1]
    if tid not in counters:
        attr = ctypes.create_string_buffer(128)
        struct.pack_into('IIQ', attr, 0, 0, 128, 1)
        struct.pack_into('QQ', attr, 32, 3, (1 << 5) | (1 << 6))
        fd = libc.syscall(298, attr, tid, -1, -1, 8)
        if fd < 0: raise RuntimeError(os.strerror(ctypes.get_errno()))
        counters[tid] = fd
    return struct.unpack('QQQ', os.read(counters[tid], 24))

class Finish(gdb.FinishBreakpoint):
    """Accumulate one inclusive invocation and its caller stack."""
    def __init__(self, key, before, stack):
        super().__init__(internal=True)
        self.key, self.before, self.stack = key, before, stack
    def stop(self):
        after = count()
        delta = [a-b for a,b in zip(after, self.before)]
        if delta[1] != delta[2]: errors.append('multiplexed: ' + self.key)
        entry = results.setdefault(self.key, dict(instructions=0, calls=0, stacks={}))
        entry['instructions'] += delta[0]
        entry['calls'] += 1
        caller = ' / '.join(self.stack)
        entry['stacks'][caller] = entry['stacks'].get(caller, 0) + delta[0]
        return False
    def out_of_scope(self):
        errors.append('unfinished: ' + self.key)

class Start(gdb.Breakpoint):
    """Install a return counter when the inferior enters a selected symbol."""
    def __init__(self, symbol, name):
        super().__init__('*'+symbol, internal=True)
        self.name = name
    def stop(self):
        try:
            stack = [self.name]
            if '_Pcs' in self.name:
                frame = gdb.newest_frame()
                stack = []
                while frame and len(stack) < 24:
                    stack.append(frame.name() or '?')
                    frame = frame.older()
            Finish(self.name, count(), stack)
        except Exception as e:
            errors.append(self.name+': '+str(e))
        return False

for item in config['symbols']:
    Start(item['symbol'], item['name'])
gdb.execute('set pagination off')
gdb.execute('set confirm off')
gdb.execute('set print thread-events off')
gdb.execute('set debuginfod enabled off')
gdb.execute('run')
json.dump(dict(results=results, errors=errors), open(config['output'], 'w'), indent=2)
if errors: raise RuntimeError(str(errors))
