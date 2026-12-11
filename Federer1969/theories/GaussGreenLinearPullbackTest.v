(** Federer (1969), 4.5.6, pp. 478–479. The change to an
    orthogonal frame gives an actual compact pullback test. Its
    values agree everywhere and its support lies in the preimage
    of the target test support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity
  NormRegularityOperations NormBoundedLinearTopology InnerNorm
  HilbertFormCompactness
  FiniteCoordinates NormFiniteLinearBound
  AlternatingForms CurrentCoefficientNorms CurrentSpaces
  CurrentEuclideanLinearSmooth
  SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation SmoothFunctionSupport
  SmoothFormPullbackSealed SmoothFormPullbackUP
  SmoothPullbackCutoffTests CurrentSupportAgreement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenLinearPullbackTest.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variables U V : set X.
Hypothesis (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x).
Local Notation DT A hA := (@current_test_space R h2 n A hA j).
Local Notation sv := (@current_smooth_value R h2 n U hU j).
Local Notation tv := (@current_test_value R h2 n U hU j).
Local Notation hE := (@current_smooth_space_laws R h2 n V hV j).

Variables (q g : Hom X X).
Hypothesis hGQ : cancel q g.
Hypothesis (hImage : forall x, U x -> V (q x)) (hBack : forall x, V x ->
  U (g x)).
Local Notation hClass := (@current_euclidean_linear_smooth R n n q U hU).
Local Notation pull := (@SmoothFormPullback.operator R h2 n n j U V hU hV
  q hImage hClass).

(** Source for [gauss_green_linear_pullback_test]: the coordinate
    change in 4.5.6 uses the original pullback of a compact test.
    The compact preimage of its support gives a global replacement. *)
Lemma gauss_green_linear_pullback_test (phi : DT V hV) :
  exists psi : DT U hU, forall x, U x ->
    tv psi x = sv (pull (smooth_test_inclusion hE phi)) x.
Proof.
have [K hK] := smooth_test_support_bound hE phi.
have hG : continuous (fun x : XT => (g x : XT)).
  exact: (@norm_bounded_linear_continuous R X X NX NX hNX hNX g
    (norm_finite_linear_bounded hNX hNX (@coordinate_basisP R n) g)).
pose A := g @` smooth_compact_carrier K.
have hA : @compact XT A := continuous_compact (continuous_subspaceT hG)
  (smooth_compact_is_compact K).
have hAU : A `<=` U.
  move=> x [y hy <-]; exact: hBack _ (smooth_compact_in_domain K y hy).
pose L := @Build_smooth_compact_set R X NX hNX U A hAU hA.
have hInside x : U x -> smooth_compact_carrier K (q x) -> smooth_compact_carrier
  L x.
  move=> _ hx; exists (q x); [exact hx|exact: hGQ x].
have [Q [_ [W [_ [hAll [_ hOn]]]]]] :=
  @smooth_pullback_compact_locus_tests R h2 n n j U V hU hV U
    (fun _ hx => hx) q hImage hClass K L hInside.
exists (Q (smooth_test_inclusion hE phi))=> x hx.
exact: (hOn (smooth_test_inclusion hE phi) hK x (hAll x hx)).
Qed.
End GaussGreenLinearPullbackTest.
