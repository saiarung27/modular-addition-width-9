# MAIS-O62 bounded mixed-frequency pilot, 2026-12-21

Target: exact one-hot mod-9 addition over all inputs with 15 squared-additive hidden units. No exact candidate found. This is not a lower-bound proof.

Model: constant activation plus two pure units per Fourier frequency and a group of mixed units (five mod 7, six mod 9). Normalize each nonconstant activation to mean 1; report the Frobenius norm of the nonconstant readout and of the complete residual. Ridge search followed by unregularized variable projection. Local calibration only; positive starts were perturbations of the known witness, not blind rediscovery. Seeds and caps are in mixed.py. No general claim about the family.

Source: Mitchell Owen et al., https://github.com/Math-for-AI-Safety/MAIS/issues/2 . Upstream certificate and verifier are not redistributed here. Obtain:
https://github.com/user-attachments/files/33694057/mais-o62-followup-v2.zip
SHA-256: 0d5f086b9c36fa4690153aea3f19549f26f0b669f4438addef2486426ba95c20
Extract the two files cert_p7_H12.json and verify_tower.py under mais-o62-followup/certificates/ next to mixed.py. The newer upstream discussion is https://github.com/Math-for-AI-Safety/MAIS/issues/94 .

Run in order (Python, NumPy 2.3.5, SciPy 1.17.0, mpmath):
```sh
python verify_tower.py cert_p7_H12.json
OPENBLAS_NUM_THREADS=1 python mixed.py
OPENBLAS_NUM_THREADS=1 python mixed.py polish
```

The source verifier passed all 343 mod-7 identities and real-root checks. As a planted error, the test modified the expected value at (0,0,0) from 1 to 0 and ran the a=0 slice, which returned exit 1 and one nonzero identity. Four locally perturbed mod-7 starts finished with numerical Frobenius residuals at most 2.5e-14. Mod 9 had five starts; best residual was 1.24e-7 with readout norm 1.97e7 and smallest singular value 1.26e-7. This is a near-fit with ill-conditioned activations, not a solution or evidence of impossibility. No Lean replay was run.
