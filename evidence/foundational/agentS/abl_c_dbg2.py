import os, sys
sys.path.insert(0, '.')
sys.argv = ['x']
import importlib.util
spec = importlib.util.spec_from_file_location('ablc', 'abl_c.py')
# re-import pieces without running the main prints: copy needed functions by exec of the file up to the cands
src = open('abl_c.py').read().split("X, Xp = ('at', 0, True)")[0]
ns = {'__file__': os.path.abspath('abl_c.py')}
exec(compile(src, 'abl_c_part', 'exec'), ns)
V = ns['V']; C = ns['C']; dot = ns['dot']
X, Xp = ('at', 0, True), ('at', 0, False)
G = [X, Xp]; a, b = (0, ()), (1, ()); x = V('x')
I = [[('s', +1, a, x), ('s', -1, b, x)]]
ok, wit = ns['passes'](G, I)
print('pass:', ok)
if not ok:
    o, T, n, hit = wit
    print('v =', o, 'classes =', n, 'hit =', hit)
    for st in T: print('   test star:', st)
