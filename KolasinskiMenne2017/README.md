# Kolasiński and Menne (2017)

Rocq formalisation of material from Sławomir Kolasiński and Ulrich Menne,
*Decay rates for the quadratic and super-quadratic tilt-excess of integral
varifolds*, NoDEA Nonlinear Differential Equations and Applications 24,
article 17 (2017).
[Published article](https://doi.org/10.1007/s00030-017-0436-z).
[Preprint](https://arxiv.org/abs/1501.07037).

## Lemma 3.1

[SecondFundamentalFormProjector.v](theories/SecondFundamentalFormProjector.v)
states the three identities for the actual relative differential of the
tangent projector and Allard's second fundamental form. The differential
is represented as a graph on tangent vectors, with its composition with
the tangent projector represented by a bounded ambient linear map.
The norm of that linear map uses the operator norm on its codomain of
endomorphisms.

The proof differentiates the projector identity to obtain the two
off-diagonal blocks. Differentiating the pairing with a normal field
identifies the first block with the second fundamental form. Symmetry gives
the ambient pairing, and Cauchy–Schwarz on the tangent and normal
components gives the upper norm bound. Evaluating at tangent unit vectors
gives the reverse bound. The supremum includes zero to cover tangent
dimension zero.

## Lemma 7.5(2)

[ScalarCompositionApproximateDifferential.v](theories/ScalarCompositionApproximateDifferential.v)
proves the bound for the approximate differential of a scalar Lipschitz
composition of a multiple point map. The statement includes the agreement
of the affine model with the map at the base point, as required by the
paper's definition. It gives the bound on each vector, which yields the
operator norm bound. The proof compares the two approximation errors on
a common set of density one and takes probes in each tangent direction.
The result is Lemma 7.7(2) in arXiv:1501.07037v2.

## Build and audit

From the repository root, run `make KolasinskiMenne2017` to build this library and its dependencies.