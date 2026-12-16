(** Kolasiński, Lemma 10.16(a). The integral over the open unit
    ball controls every norm on the space of polynomials through
    degree b-1. The proof uses Federer’s finite-dimensional
    norm comparison and the positivity of Lebesgue measure on open sets. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm HilbertFormCompactness
  Hom NormMetric RealNormUP SubspaceCarrier PolynomialFunctions FiniteInnerPolynomialSmoothness FiniteCoordinates
  NormDifferentialUP NormOpenDomainLaws NormClassHigherFirst NormClassOneUP ContinuousMultilinearSealed EuclideanClassZeroContinuity
  EuclideanDistributionMeasureContext EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral MeasureNonnegativeSubsetBound RadonMeasureUP
  CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact ContinuousEqualizerClosed
  ContinuousRadonFieldLocalIntegral CurrentMeasurableMultiplierUP RestrictedIntegralIdentity
  TotalScalarCutoff RealSubsetIntegralGraph RealTotalCharacteristicBounds SummableRealFunctionUP PartialZeroExtension.
From MK2 Require Import ComparisonPolynomialSpace ComparisonPolynomialZero ComparisonIntegralNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonPolynomialIntegral.
Variables (R : realType) (m l b : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation Z j := (@ContinuousMultilinear.space R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation ZN j := (@ContinuousMultilinear.norm R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation hZ j := (@ContinuousMultilinear.laws R j (E m) (E l) (N m) (N l) (hN m) (hN l)).
Local Notation P := (subspace_space (@mk2_comparison_polynomial_subspace R m l b)).
Local Notation value := (@mk2_comparison_polynomial_eval R m l b).
Local Notation U := (@metric_open_ball R (X m) 0 1).
Local Notation K := (@metric_closed_ball R (X m) 0 1).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu := (measure_restrict Leb U).
Local Notation norm p := (fun x : X m => N l (value x p)).
Local Notation polynomial p := (polynomial_from_forms (subspace_val p)).

Lemma mk2_10_16_comparison_polynomial_evaluation_continuous (p : P) :
  continuous (fun x : X m => (value x p : X l)).
Proof.
have interior x : setT x -> norm_domain_interior (N m) setT x by move=> _; exact: norm_full_domain_interior.
have regular := @finite_inner_polynomial_smooth R (E m) (E l) _ (IP m) (N l) (hN l)
  m (@coordinate_basis R m) (@coordinate_basisP R m)
  (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => hZ j) setT interior (polynomial p).
have [D C1] := (@norm_class_higher_first R (E m) (E l) (N m) (N l) (hN m) (hN l)
  (fun j => Z j) (fun j => ev j) (fun j => ZN j) (fun j => hZ j) setT (polynomial p)).1 (regular 1%N).
exact: (@euclidean_class_zero_continuous R m l (polynomial p) (norm_class_one_zero C1)).
Qed.

Lemma mk2_10_16_comparison_polynomial_unit_ball_integrable (p : P) :
  exists c : R, is_measure_integral mu (real_total_integrand (norm p)) c%:E.
Proof.
have measure_Leb := @euclidean_lebesgue_is_measure R m.
have radon_Leb := @euclidean_lebesgue_radon R m.
have open_U := @metric_open_ball_open R (X m) (0:X m) 1.
have measured_U := @radon_open_measurable R (X m) Leb radon_Leb U open_U.
have within : U `<=` K by move=> x near; exact: ltW near.
have cont : continuous (fun x : X m => (value x p : real_norm_metric_space (hN l))).
  move=> x; exact: (continuous_comp (@mk2_10_16_comparison_polynomial_evaluation_continuous p x)
    (@euclidean_distribution_inner_to_norm R l (value x p))).
have local := @continuous_radon_field_locally_summable R (X m) (E l) (N l) (hN l) Leb measure_Leb radon_Leb
  (fun x => value x p) cont.
have [d value_K] := local.2 K (@euclidean_closed_metric_ball_compact R m 0 1).
pose cutoff := total_scalar_cutoff K (norm p).
have total_K := (@real_subset_integral_total R (X m) Leb K (norm p) cutoff d%:E
  (@total_scalar_cutoff_on R (X m) K (norm p)) (@total_scalar_cutoff_off R (X m) K (norm p))).1 value_K.
have cutoff0 x : 0 <= cutoff x.
  rewrite /cutoff; case: (pselect (K x))=> Kx.
  - rewrite (@total_scalar_cutoff_on R (X m) K (norm p) x Kx); exact: inner_norm_nonnegative.
  by rewrite (@total_scalar_cutoff_off R (X m) K (norm p) x Kx).
have [value_U [nonnegative upper]] := @nonnegative_zero_extension_integral_bound R (X m) Leb measure_Leb U
  (real_total_integrand cutoff) d%:E measured_U total_K (@real_total_nonnegative_almost R (X m) Leb measure_Leb cutoff cutoff0).
pose c := measure_lower_integral Leb (partial_function_zero_extension 0%E U (real_total_integrand cutoff)).
have finite : c \is a fin_num by rewrite (ge0_fin_numE nonnegative); exact: le_lt_trans upper (ltry _).
exists (fine c); rewrite fineK //.
apply: ((@restricted_integral_zero_extension_iff R (X m) Leb measure_Leb U _ _ measured_U).2).
apply: (measure_integral_graph_equivalent _ value_U)=> x z.
case: (pselect (U x))=> Ux; last by rewrite !partial_function_zero_extension_off.
rewrite !partial_function_zero_extension_on // !real_total_integrand_graph /cutoff.
by rewrite (@total_scalar_cutoff_on R (X m) K (norm p) x (within x Ux)).
Qed.

Theorem mk2_10_16_polynomial_integral_comparison (G : P -> R) :
  is_real_norm G -> exists C : R, 0 < C /\ forall p a,
    is_measure_subset_integral Leb U (real_total_integrand (norm p)) a%:E -> G p <= C*a.
Proof.
move=> norm_G.
have measure_Leb := @euclidean_lebesgue_is_measure R m.
have radon_Leb := @euclidean_lebesgue_radon R m.
have measure_mu := measure_restrict_is_measure measure_Leb U.
have open_U := @metric_open_ball_open R (X m) (0:X m) 1.
have measured_U := @radon_open_measurable R (X m) Leb radon_Leb U open_U.
have integrable := @mk2_10_16_comparison_polynomial_unit_ball_integrable.
have separates p : measure_almost_everywhere mu [set x | value x p = 0] -> p = 0.
  move=> zero.
  have on_unit : forall x, N m x < 1 -> (polynomial p) x = 0.
    move=> x small_x; apply: contrapT=> different_x.
    pose B := U `&` (fun y : X m => (value y p : X l)) @^-1` (~` [set (0:X l)]).
    have open_B : open B.
      apply: openI; first exact open_U.
      have closed_zero : closed [set (0:X l)].
        exact: (compact_closed (@metric_hausdorff R (X l)) (@compact_set1 (X l) 0)).
      have complement : open (~` [set (0:X l)]).
        exact: (closed_openC closed_zero).
      exact: (@open_comp (X m) (X l) _ _ (fun y _ => @mk2_10_16_comparison_polynomial_evaluation_continuous p y) complement).
    have Bx : B x.
      split; last exact different_x.
      by move: small_x; rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
    have null : Leb B = 0%E by exact zero.
    by have h := @euclidean_distribution_measure_open_positive R m B x open_B Bx; rewrite null ltxx in h.
  have zero_P := @mk2_10_16_polynomial_zero_on_unit_ball R (E m) (E l) (N m) (N l) (hN m) (hN l)
    (polynomial p) on_unit.
  apply: subspace_val_injective.
  apply: (can_inj (polynomial_from_formsK (@pchar_num R))).
  by rewrite zero_P !linear0.
have [d [e basis_e]] := @mk2_comparison_polynomial_finite_basis R m l b.
have [C [C0 bound]] := @mk2_10_16_integral_norm_comparison R (X m) P (E l) mu value (N l) G d e
  measure_mu (hN l) norm_G basis_e integrable separates.
exists C; split; first exact C0.
move=> p a actual; apply: bound.
exact: ((@restricted_integral_zero_extension_iff R (X m) Leb measure_Leb U _ _ measured_U).2 actual).
Qed.

End ComparisonPolynomialIntegral.
