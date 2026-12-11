(** Federer (1969), 5.2.7, p. 542: the two radial profiles are bounded
    on the compact unit sphere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormClassOneUP NormCompactFunctionBound
  NormDirectionalLimitation GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerNorm HilbertFormCompactness RealExponentialSealed RealExponentialLaws
  HomogeneousPolynomialFunctions PolynomialDiagonalNorm FiniteInnerSymmetricFormBounds
  EssentialHomogeneityUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelUnitBounds.
Variable R : realType.
Variable m : nat.
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation X := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation punctured := (fun x : X=> is_true (x != 0)).

(** Source for [kernel_polynomial_unit_bound]: Federer 5.2.7, p. 542,
    the norm of the logarithmic coefficient on the unit sphere. The
    finite-dimensional source makes every polynomial coefficient form
    bounded. Its divided diagonal represents the polynomial. *)
Lemma kernel_polynomial_unit_bound degree (P : X -> V) :
  kernel_logarithmic_polynomial degree P ->
  exists A : R, 0 <= A /\ forall x, N x = 1 -> NV (P x) <= A.
Proof.
move=>[hZero|[d [_ [phi hPhi]]]].
- exists 0; split; first exact: lexx.
  move=>x _; by rewrite hZero (real_seminorm_zero hNV.1).
- have [C [hC hBound]] := @finite_inner_symmetric_form_bounded R X V
    (@euclidean_inner_product R m) hB NV hNV.1 m
    (@coordinate_basis R m) (@coordinate_basisP R m) d phi.
  pose a := (d`!%:R : R)^-1.
  exists (`|a|*C); split; first exact: mulr_ge0 (normr_ge0 a) hC.
  move=>x hx; rewrite hPhi sform_polynomial_diagonal_value (real_seminorm_scale hNV.1).
  have hProd : (\prod_(i<d) N (tnth [tuple x | j<d] i)) = 1.
    by apply: big1=>i _; rewrite tnth_mktuple hx.
  have h := hBound [tuple x | j<d].
  rewrite hProd mulr1 in h.
  have hScaled := ler_wpM2l (normr_ge0 a) h.
  exact hScaled.
Qed.

(** Source for [essentially_homogeneous_kernel_bounded_unit_profiles]:
    Federer 5.2.7, p. 542. The logarithmic polynomial and homogeneous
    term admit finite bounds on the unit sphere. Since log 1=0,
    the homogeneous term there is the original continuous kernel. *)
Theorem essentially_homogeneous_kernel_bounded_unit_profiles degree (K P Q : X -> V) :
  norm_class_zero N NV punctured K ->
  kernel_logarithmic_polynomial degree P ->
  (forall x, punctured x -> K x = RealExponential.logarithm (N x) *: P x + Q x) ->
  exists A B : R, 0 <= A /\ 0 <= B /\
    (forall x, N x = 1 -> NV (P x) <= A) /\ (forall x, N x = 1 -> NV (Q x) <= B).
Proof.
move=>hContinuous hP hK.
have [A [hA hBoundA]] := kernel_polynomial_unit_bound hP.
pose sphere : set X := [set x|N x = 1].
have hSphereCompact := @finite_norm_unit_sphere_compact R X N hN m
  (@coordinate_basis R m) (@coordinate_basisP R m).
have hSpherePunctured : sphere `<=` punctured.
  move=>x hx.
  change (N x = 1) in hx.
  change (x != 0).
  rewrite -(@real_norm_positive R X N hN.1 hN.2) hx.
  exact: ltr01.
have [B [hB0 hBoundB]] := @norm_class_zero_compact_bounded R X V N NV hN hNV
  punctured sphere K hSphereCompact hSpherePunctured hContinuous.
exists A, B; split; first exact: hA.
split; first exact: ltW hB0.
split; first exact: hBoundA.
move=>x hx.
have hValue := hK x (hSpherePunctured x hx).
rewrite hx real_logarithm_one scale0r add0r in hValue.
rewrite -hValue; exact: hBoundB.
Qed.
End KernelUnitBounds.
