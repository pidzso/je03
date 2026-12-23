# python gen/mutate.py <file> <data name> <output file>: writes the file with the first two labels of the first copy
# of the named data swapped. The output file must not exist.
import os, sys
f, d, out = sys.argv[1:]
s = open(f, encoding='utf-8').read()
i = s.index('def %s : ' % d); j = s.index(':= [\n  [', i) + 8
a, b = s[j:j + 3], s[j + 4:j + 7]
assert a != b and s[j + 3] == '_'
open(out, 'x', encoding='utf-8', newline='\n').write(s[:j] + b + '_' + a + s[j + 7:])
print(os.path.basename(f), d, 'first copy, first row: labels', a, b, 'swapped')
