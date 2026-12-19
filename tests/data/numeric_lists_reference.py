# Makes numeric_lists.tsv, the softmax and bits-per-word values of tests/numeric.rs, with Python's decimal: python numeric_lists_reference.py
import random
from decimal import Decimal as D, getcontext, localcontext
getcontext().prec = 120
getcontext().Emax = 10**12; getcontext().Emin = -10**12
R = random.Random(20261204)
def out(v):
    with localcontext() as c:
        c.prec = 60
        return str(+v).replace('E', 'e').replace('e+', 'e')
def log1p(r):
    if r < D('1e-200'): return r - r * r / 2
    with localcontext() as c:
        c.prec = 120 + max(0, -r.adjusted())
        return (1 + r).ln()
LN2 = D(2).ln()
rows = []
def softmax(z, y):
    x = [D(t) for t in z]
    others = [v for i, v in enumerate(x) if i != y and v.is_finite()]
    r = sum((v - x[y]).exp() for v in others)          # (1 - p) / p
    loss = log1p(r) if r < 1 else r.ln() + log1p(1 / r)
    for part, v in (('p', 1 / (1 + r)), ('rest', r / (1 + r)), ('logp', -loss), ('loss', loss), ('bits', loss / LN2), ('gradient', -r / (1 + r))):
        rows.append((part, str(y), ' '.join(z), out(v)))
for z, y in ((['0', '1e-30'], 0), (['0', '-1e9'], 1), (['0', '-9999'], 0), (['1', '0.99999999999999999999'], 1)):
    softmax(z, y)
# e^-(10^33) is nothing beside the 60 digits
for part, v in (('logp', D('-1e33')), ('loss', D('1e33')), ('bits', D('1e33') / LN2)): rows.append((part, '1', '3.4e38 3.39999e38', out(v)))
def words(kind, xs, n, total): rows.append((kind, str(n), ' '.join(xs), out(total / n / LN2)))
for seed in (20261204, 1, 2, 3):
    R.seed(seed)
    for n in (2, 3, 5, 20):
        for spread in (1, 30, 3000):
            for _ in range(2):
                c = R.choice([0, 0, 1000, -100000])
                z = [f'{R.gauss(c, spread):.{R.choice([2, 6, 15])}f}' for _ in range(n)]
                if n > 3: z[0] = '-inf'; z[2] = z[1]
                softmax(z, R.randrange(1, n)); softmax(z, max(range(1, n), key=lambda i: float(z[i])))
    for n in (1, 3, 10, 200):
        for _ in range(5):
            xs = [f'{R.expovariate(.3):.{R.choice([4, 9, 17])}f}' for _ in range(n)]
            words('losses', xs, n, sum(map(D, xs)))
            ps = [R.choice([f'{R.random():.{R.choice([3, 8, 17])}f}', f'{R.random():.8f}e-{R.randrange(40)}', '0.' + '9' * R.randrange(5, 25)]) for _ in range(n)]
            ps = [p if D(p) else '1' for p in ps]
            words('probabilities', ps, n + 2, -sum(D(p).ln() if D(p) < D('.9') else -log1p(1 / D(p) - 1) for p in ps))
with open(__file__.replace('_reference.py', '.tsv'), 'w', newline='\n') as fh:
    fh.write('# question, the class or the number of words, the numbers, the value to 60 digits (numeric_lists_reference.py)\n')
    for r in rows: fh.write('\t'.join(r) + '\n')
print(len(rows))
