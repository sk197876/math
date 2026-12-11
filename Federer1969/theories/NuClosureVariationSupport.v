(** Federer (1969), 4.2.26, pp. 425–427 and 431. The
    modular variation is carried by every compact containing
    the modular support, using shrinking approximants. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology cardinality.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric MetricOpenShrinking MetricClosedBalls
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet VectorSetSum EuclideanClosedSupportTube
  CurrentDomain CurrentSpaces NormalCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions CurrentRadonSupport IntegralClosureBall
  BoundaryRectifiabilityLocalReplacement MeasureUP MeasureBasic
  MeasureAlmostBasic MeasurePushforward CurrentIntegrationCriterion
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuSplit
  FlatChainsModNuVariationClosed FlatChainsModNuWeakVariation
  NormalisedCurrentSealed DeformationTheoremTranslation
  NuDeformationTranslationVariation NuDeformationApproximationSupportSequence
  NuDeformationApproximationSupportPair.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuClosureVariationSupport.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation IF := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation sptNu := (@nu_support R h2 n Full hFull nu m).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu m).
Local Notation Mu := (@nu_variation R h2 n Full hFull nu m).
Local Notation Gamma := (@nu_deformation_variation R h2 n nu m).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation q := (@nu_deformation_approximation_error R).

(** Source for [nu_closure_small_tube_separation]: closed support
    in the support-constrained approximation of Federer 4.2.26,
    pp. 425–427. Any point outside the compact stays outside all
    sufficiently small tubes. *)
Local Lemma nu_closure_small_tube_separation (A : set E) (x : E) :
  compact A -> ~ A x -> exists i, ~ tube A (q i) x.
Proof.
move=> hA hx.
have hOpen : open (~` A) := closed_openC
  (compact_closed (@metric_hausdorff R E) hA).
have [r [hr hBall]] := @metric_open_contains_closed_ball R E (~` A) x hOpen hx.
have [i hi] := nu_deformation_approximation_error_small hr.
exists i; move/vector_set_sum_membership=> [a [b [ha [hb e]]]].
have hNear : metric_closed_ball x r a.
  change (is_true (mdist x a <= r)).
  rewrite inner_metric_distanceE e addrAC subrr add0r.
  exact: le_trans hb (ltW (hi i (leqnn i))).
exact: (hBall a hNear ha).
Qed.

(** Source for [nu_closure_variation_of_supported]: the support
    equation in Federer 4.2.26, p. 427, in ambient variation form.
    Use open-set lower semicontinuity on complements of closed tubes. *)
Lemma nu_closure_variation_of_supported (T : C) (A : set E) :
  IF T -> (Mnu T < +oo)%E -> compact A -> sptNu T `<=` A ->
  Gamma T (~` A) = 0%E.
Proof.
move=> hT hMT hA hSup.
have [r [hr [hKT [Ys hY]]]] :=
  @nu_deformation_support_approximation_ball R h2 n nu m T hT.
pose K := @closed_ball_index R n 0 r.
pose hYRep i := (integral_current_normal_supported (hY.1.1 i)).1.1.1.
pose B i := [set z : UT | ~ tube A (q i) (set_val z)].
have eMu := @nu_variationE R h2 n Full hFull nu K m T Ys
  hYRep hT hMT hKT hY.1.
have [hm _] := @nu_variation_total R h2 n Full hFull nu m T hT hMT.
have hZero i : Mu T (B i) = 0%E.
  have hClosed : @closed E (tube A (q i)) :=
    compact_closed (@metric_hausdorff R E)
      (@euclidean_closed_support_tube_compact R n A (q i) hA).
  have hOpen : open (B i) := ((@continuousP UT E set_val).1
    (@deformation_domain_val_continuous R n)) _ (closed_openC hClosed).
  apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT eMu.
  apply/lee_addgt0Pr => e he; rewrite add0e.
  have [N hN] := @nu_variation_open_eventual R h2 n Full hFull nu K m T Ys
    hYRep (B i) e hT hKT hY.1 hMT hOpen he.
  have [M hM] := nu_deformation_approximation_error_small
    (@nu_deformation_approximation_error_positive R i).
  pose k := maxn N M.
  have hYB : spt (Ys k) `<=` tube A (q i).
    move=> x hx; apply: (@euclidean_closed_support_tube_mono R n
      (sptNu T) A (q k) (q i) hSup _ x (hY.2.1 k x hx)).
    exact: ltW (hM k (leq_maxr N M)).
  have hOut := @current_radon_outside_support_null R h2 n m Full hFull
    (Ys k) (hYRep k).
  have hZeroY : @NormalisedCurrent.measure R h2 n m Full hFull
      (Ys k) (hYRep k) (B i) = 0%E.
    apply: (measure_null_subset (nu_variation_measure hYRep k) _ hOut).
    by move=> z hz hz'; exact: (hz (hYB _ hz')).
  by have := hN k (leq_maxl N M); rewrite hZeroY add0e.
change (Mu T [set z : UT | ~ A (set_val z)] = 0%E).
apply: (measure_null_subset hm _
  (@measure_null_countable_union R UT _ (Mu T) hm
    setT B (countableP _) (fun i _ => hZero i))).
move=> z hz.
have [i hi] := @nu_closure_small_tube_separation A (set_val z) hA hz.
by exists i.
Qed.
End NuClosureVariationSupport.
