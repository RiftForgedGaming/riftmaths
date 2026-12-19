# Makes numeric_elementwise.tsv, the reference values of tests/numeric.rs, with Python's decimal (its exp, ln and sqrt): python numeric_reference.py
import random
from decimal import Decimal as D, getcontext, ROUND_HALF_EVEN, localcontext
getcontext().prec = 5200
getcontext().Emax = 10**9; getcontext().Emin = -10**9
R = random.Random(20261203)
def num(d): return format(d, 'f') if abs(d.adjusted()) < 60 else str(d).replace('E', 'e').replace('e+', 'e')
def rnd(n): return D(R.randrange(1, 10**n))
with localcontext() as c:
    c.prec = 300; LN2 = D(2).ln()
def val(f, x):
    with localcontext() as c:
        c.prec = 90 + (max(0, -(x - 1).copy_abs().adjusted()) if f in ('log', 'log2') and x != 1 else 0)
        if f == 'exp': v = x.exp()
        elif f == 'sqrt': v = x.sqrt()
        elif f == 'log': v = x.ln()
        else: v = x.ln() / D(2).ln()
        c.prec = 60
        return +v
rows = []
def add(f, x): rows.append((f, num(x), str(val(f, x)).replace('E', 'e').replace('e+', 'e')))
for seed in (20261203, 1, 2, 3):
    R.seed(seed)
    for f in ('exp', 'log', 'log2', 'sqrt'):
        for i in range(60):
            x = rnd(R.randrange(1, 18)).scaleb(-R.randrange(0, 18))
            if f == 'exp':
                x = x % 10000
                if R.random() < .5: x = -x
            add(f, x)
    for k in range(1, 40):
        with localcontext() as c:
            c.prec = R.choice([10, 20, 40, 100, 190]); x = +(LN2 * R.randrange(1, 14000)) + 0
        add('exp', x if R.random() < .5 else -x)
for e in (1, 5, 17, 40, 80, 190):
    for s in (1, -1):
        x = 1 + s * D(1).scaleb(-e)
        for f in ('log', 'log2', 'sqrt'): add(f, x)
        add('exp', s * D(1).scaleb(-e))
for x in (D('4.9406564584124654e-324'), D('1.7976931348623157e308'), D('1.401298464324817e-45'), D('3.4028234663852886e38'), D('1e-4343'), D('1e4343')):
    for f in ('log', 'log2', 'sqrt'): add(f, x)
for x in (D(10000), D(-10000), D('0.5'), D(-1), D(1)): add('exp', x)
with open(__file__.replace('reference.py', 'elementwise.tsv'), 'w', newline='\n') as fh:
    fh.write('# function, x, the value to 60 digits (numeric_reference.py)\n')
    for r in rows: fh.write('\t'.join(r) + '\n')
print(len(rows))
