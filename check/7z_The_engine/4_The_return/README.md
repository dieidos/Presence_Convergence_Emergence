# The return

**Scope.** The paper distinguishes the engine scheduler (Implementation) from the SDK read-back.
This test reopens two sealed trails in a new process. It does not interrupt or restart an arithmetic
computation or compare the internal state of the scheduler.

**What is done.** `resume.py` is run by another process than the one that sealed, and can be run again at any
later time. It reads both trails again and compares them: the honest trail with what the First Hand read after sealing, the
altered trail with what the Third Hand read once it had taken it up again. The door is hosted, and the trails are
read back as they are kept.

**Result** (`../expected.json`, `4_return`): both comparisons must be true. The bytes compared are UTF-8
encodings of compact JSON with sorted keys. They cover the codes, act count and fingerprint of each trail,
plus the rectified ranks of the altered trail. They do not include the receipt files or raw network responses.
