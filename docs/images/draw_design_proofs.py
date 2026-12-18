# Generates the drawings of docs/DESIGN-PROOFS.md. Run from the repository root:
#   python docs/images/draw_design_proofs.py
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from svgkit import S  # noqa: E402

RED, GREEN, GREY = '#a33a1f', '#1f7a3f', '#3a3e47'

# 1. How the proof is built
s = S(940, 470, 'How the design proof is built',
      'One model of the whole cluster, five invariants that hold in every reachable state, and the statements of the '
      'specification proven from them. Untrusted parts may propose anything; only the proven checks decide what enters the log.')
s.box(30, 40, 250, 170, 'proven', 'Cluster model', ['the log: entries accepted', 'only by the proven checks', 'node agents: start, deliver,', 'connect, admit'], 15)
s.box(30, 240, 250, 190, 'untrusted', 'Untrusted, any order', ['network: replays every', 'signed action, any time', 'scheduler: any placement', 'node VMs: kill pods', 'other owners'], 15)
s.arrow([(155, 240), (155, 212)], GREY)
s.text(165, 230, 'propose', 12, GREY, 'start', italic=True)
inv = [('Structure', 'instances, starts, requests'), ('Ownership', 'who signed what'),
       ('Runs', 'node events vs log positions'), ('Limits', 'instances per object'), ('Capacity', 'load per node')]
for i, (h, t) in enumerate(inv):
    y = 40 + i * 80
    s.box(340, y, 230, 62, 'data', h, [t], 14)
    s.arrow([(282, 125), (338, y + 31)], '#9aa0ab')
st = [('O1', 'one signature, one action'), ('O3, O4', 'limits and capacity'), ('O5', 'no start after a delete'),
      ('P6, O6', 'exec only if signed and logged'), ('O9', 'networks: both owners signed'),
      ('O10, O11', 'machines and owner keys')]
for i, (h, t) in enumerate(st):
    y = 40 + i * 67
    s.box(640, y, 270, 52, 'proven', h, [t], 14)
links = {0: [0, 1], 1: [1, 5, 4], 2: [2, 3, 4, 5], 3: [1], 4: [1]}
for a, bs in links.items():
    for b in bs:
        s.line([(572, 40 + a * 80 + 31), (638, 40 + b * 67 + 26)], '#c4c7ce')
s.text(475, 452, 'each statement is an Isabelle theorem for any number of owners, objects, nodes and machines', 13, GREY, italic=True)
s.save('proof-map')

# 2. Log positions
s = S(940, 330, 'Log positions and node events',
      'The state at position k is the result of the entries before k. A start of pod p on node n happens only after the '
      'entry Started(p, n) at position k is committed, and that entry was accepted only because p was desired in the state at k.')
xs = [60, 170, 280, 390, 500, 610, 720]
labels = ['Owner', 'Instance p', 'Place p n', 'Owner', 'Started p n', 'Owner', '...']
kinds = ['plain', 'plain', 'plain', 'plain', 'proven', 'data', 'plain']
s.text(30, 35, 'The log', 15, GREY, 'start', bold=True)
for i, (x, l, k) in enumerate(zip(xs, labels, kinds)):
    s.box(x, 50, 100, 40, k, l, size=13)
    s.text(x + 50, 108, str(i) if i < 6 else '', 12, GREY)
s.text(560, 128, 'k', 13, GREEN, bold=True)
s.text(670, 128, 'j: delete source', 13, '#17345c')
s.line([(555, 140), (555, 175)], GREEN)
s.box(330, 180, 450, 50, 'proven', 'Started(p, n) accepted in the state at k', ['p is placed on n, not retired, its source live at its version'], 13)
s.text(30, 270, 'Node agent', 15, GREY, 'start', bold=True)
s.line([(150, 265), (905, 265)], '#c4c7ce', dash=True)
s.box(640, 250, 120, 30, 'proven', 'start p', size=13)
s.text(905, 305, 'the delete at j > k comes after the start in log order: it can only end the running pod', 13, GREY, 'end', italic=True)
s.save('log-positions')

# 3. Kind change attack
s = S(940, 330, 'Attack: an update that changes the kind of an object',
      'Owner A creates a pod object and updates it into a UseApproval for owner B\'s network. B never signed it, yet A\'s pod '
      'is joined to B\'s network. With the rule that an update keeps the kind, the update is refused.')
s.text(30, 32, 'As the specification text stood (checked in Isabelle: Attacks.kind_change_attack)', 15, RED, 'start', bold=True)
steps = [('B creates', ['network N']), ('A creates', ['pod P and pod Q']), ('A updates Q', ['into "UseApproval:', 'N for P"']),
         ('Connected(P, N)', ['accepted']), ('A\'s pod on', ['B\'s network'])]
for i, (h, t) in enumerate(steps):
    x = 30 + i * 180
    s.box(x, 55, 160, 80, 'bad' if i >= 2 else 'plain', h, t, 14)
    if i:
        s.arrow([(x - 20, 95), (x - 2, 95)])
s.text(30, 168, 'B signed nothing about A\'s pod: the approval is owned by A, not by the owner of N.', 13, RED, 'start', italic=True)
s.line([(30, 190), (910, 190)], '#d9dbe0')
s.text(30, 222, 'With the rule "an update keeps the kind of the object"', 15, GREEN, 'start', bold=True)
for i, (h, t, k) in enumerate([('A updates Q', ['into an approval'], 'plain'), ('refused', ['a pod stays a pod'], 'proven'),
                               ('O9 proven', ['every approval is signed', 'by the resource\'s owner'], 'proven')]):
    x = 30 + i * 300
    s.box(x, 240, 260, 70, k, h, t, 14)
    if i:
        s.arrow([(x - 38, 275), (x - 2, 275)])
s.save('kind-change')

# 4. Admission attacks
s = S(940, 360, 'Attacks on owner admission',
      'Top: the cluster owner admits its own key and then owns a pod. Bottom: owner A turns its pod into an admission of a new '
      'key, which the cluster owner never admitted. Both are refused with the two rules.')
s.text(30, 32, 'The cluster owner admits its own key (Attacks.kc_admits_itself)', 15, RED, 'start', bold=True)
for i, (h, t, k) in enumerate([('cluster owner', ['admits key kc'], 'plain'), ('kc creates', ['a pod'], 'bad'),
                               ('the cluster owner', ['owns and can enter pods'], 'bad')]):
    x = 30 + i * 300
    s.box(x, 50, 260, 60, k, h, t, 14)
    if i:
        s.arrow([(x - 38, 80), (x - 2, 80)])
s.text(30, 135, 'Fix: the cluster owner\'s key is never admitted as an owner key (rule 9: the cluster owner has no access to pods).',
       13, GREEN, 'start', italic=True)
s.line([(30, 160), (910, 160)], '#d9dbe0')
s.text(30, 192, 'An owner makes its own admission (Attacks.self_made_admission)', 15, RED, 'start', bold=True)
for i, (h, t, k) in enumerate([('A creates', ['a pod'], 'plain'), ('A updates it into', ['"admit key 3"'], 'bad'),
                               ('key 3 creates objects', ['never admitted by the cluster owner'], 'bad')]):
    x = 30 + i * 300
    s.box(x, 210, 260, 60, k, h, t, 14)
    if i:
        s.arrow([(x - 38, 240), (x - 2, 240)])
s.text(30, 300, 'Fix: an update keeps the kind. Then O11 is proven: every admission is signed by the cluster owner, each key',
       13, GREEN, 'start', italic=True)
s.text(30, 320, 'is admitted at most once, and the cluster owner\'s key owns only node approvals and admissions.', 13, GREEN, 'start', italic=True)
s.save('admission-attacks')
print('drawings written')
