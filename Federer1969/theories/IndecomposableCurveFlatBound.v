(** Federer (1969), 4.2.25, p. 421: the flat distance of the currents
    f#[a, b] and g#[a, b] for nearby curves f, g.  Supporting file.

    The extension of (d) "to the general case by use of 4.2.19, 2.10.21
    and the preceding paragraph" passes to the limit of curves f_i
    converging uniformly to f.  The tool is the homotopy estimate of
    4.1.13, p. 369, in the form of 4.1.14, p. 372, with the affine
    homotopy from f o p to g o p (p : R^1 -> R the coordinate of 2.6.5,
    p. 119) and the constant majorant sigma = 1 of ||D(f o p)|| and
    ||D(g o p)|| (Rademacher's theorem 3.1.6, p. 216): if
    Lip(f) <= 1, Lip(g) <= 1, |g(t) - f(t)| <= delta for a <= t <= b
    and f(t), g(t) lie in a convex compact K for a <= t <= b, then
      F_K(g#[a, b] - f#[a, b]) <= delta (M([a, b]) + M(d[a, b]))
                              <= delta (b - a + 2),
    and consequently, for every test form phi of degree 1,
      |g#[a, b](phi) - f#[a, b](phi)| <= delta (b - a + 2) F_K(phi)
    (4.1.12, p. 367). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormDifferentialLipschitzBound NormClassZeroArithmetic
  NormRegularity InnerNorm InnerMetric InnerConvex HilbertFormCompactness
  HomSpaceTopology EuclideanHomOperator GrassmannAbbreviations
  EuclideanInnerProduct EuclideanOneCoordinate LipschitzUP LipschitzBasic
  Rademacher EuclideanLebesgueDimensions MeasureAlmostUP MeasureAlmostBasic
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentBoundarySupport CurrentPointEvaluation CurrentDirac DiracCurrentBounds
  CurrentSupportGeometry CurrentMassSealed CurrentMassBasic
  CurrentVariationSubadditive CurrentSliceFlatLength NormalCurrentsUP
  CurrentNormalOriginalFlat FlatCurrentsUP NormalisedCurrentSealed
  CurrentFlatLipschitzPushforwardSealed CurrentAffineSegmentHull
  CurrentAffineSegmentHullContinuous CurrentCompactMajorantApproximationUP
  CurrentAffineConstantWeightBound CurrentLipschitzAffineFlatBound
  CurrentFlatNorm CurrentFlatCompactMonotone CurrentFlatFormSeminormLaws
  CurrentFlatDualSeminormSealed CurrentFlatDualSeminormBasic
  SummableRealFunctionUP MeasureIntegralBounds
  IndecomposableCurveSegment IndecomposableCurveCurrent
  IndecomposableCurvePath.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurveFlatBound.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation Fu d := (fun _ : E d => True).
Local Notation hFu d :=
  (fun (x : E d) (_ : True) => @norm_full_domain_interior R (E d) (N d) x).
Local Notation C d p := (@current_space R h2 d (Fu d) (hFu d) p).
Local Notation Index := (smooth_compact_set (hN n) (Fu n)).
Local Notation DT := (@current_test_space R h2 n (Fu n) (hFu n) 1%N).
Local Notation action := (@current_value R h2 n (Fu n) (hFu n) 1%N).
Local Notation Flat K := (@current_flat_test_seminorm R h2 n 1%N (Fu n)
  (hFu n) K).
Local Notation FK K T := (@current_flat_norm R h2 n 1%N (Fu n) (hFu n) K T).
Local Notation M d p T := (@CurrentMass.value R h2 d p (Fu d) (hFu d) T).
Local Notation bd d j T := (@current_boundary R h2 d j (Fu d) (hFu d) T).
Local Notation delta d x := (@dirac_current R h2 d (Fu d) (hFu d) x).
Local Notation spt d p T := (@current_support R h2 d (Fu d) (hFu d) p T).
Local Notation seg d a b := (@indecomposable_segment R h2 d a b).
Local Notation emb := (@euclidean_one_embed R).
Local Notation prj := (@euclidean_one_project R).
Local Notation path := (@indecomposable_path R h2 n).
Local Notation plip := (@indecomposable_path_lipschitz R n).

(** Source for [indecomposable_path_majorant]: for Lip(f) <= 1 the
    constant 1 bounds ||D(f o p)(x)|| at L^1 almost all x, Federer
    3.1.6, p. 216 (Rademacher), the majorant sigma of 4.1.14, p. 372. *)
Lemma indecomposable_path_majorant (f : R -> E n) :
  plip f 1 ->
  @is_current_ae_differential_majorant R 1%N n (Fu 1%N)
    (fun x => f (prj x)) (fun _ => 1).
Proof.
move=> hf.
have [_ hLip] := @indecomposable_path_curve_lipschitz R n f 1 hf.
have hMetric : @is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R 1%N))
    (inner_metric_space (@euclidean_inner_productP R n)) setT
    (fun x => f (prj x)).
  exists 1; split; first exact: ltr01.
  split; first exact: ler01.
  by move=> x y _ _; exact: hLip x y.
have hActual := @federer_3_1_6 R 1%N n _ hMetric.
have hm := euclidean_lebesgue_is_measure R 1%N.
apply: (measure_almost_everywhere_mono hm _ hActual).
move=> x [D hD] _.
exists D; split; first exact: hD.
apply: hom_operator_norm_least; first exact: ler01.
move=> v.
exact: (norm_differential_global_lipschitz_bound (hN 1%N) (hN n) hD
  hLip v).
Qed.

(** Source for [indecomposable_path_flat_bound]: F_K(g#[a, b] -
    f#[a, b]) <= delta (b - a + 2) if Lip(f) <= 1, Lip(g) <= 1,
    |g(t) - f(t)| <= delta and f(t), g(t) in the convex compact K for
    a <= t <= b, Federer 4.1.14, p. 372 (the estimate of 4.1.13,
    p. 369, with sigma = 1), applied in 4.2.25, p. 421. *)
Lemma indecomposable_path_flat_bound (K : Index) (f g : R -> E n)
    (a b d : R) :
  is_inner_convex (smooth_compact_carrier K) -> a <= b -> 0 <= d ->
  plip f 1 -> plip g 1 ->
  (forall t, a <= t <= b ->
    smooth_compact_carrier K (f t) /\ smooth_compact_carrier K (g t)) ->
  (forall t, a <= t <= b -> N n (g t - f t) <= d) ->
  (FK K (path g a b - path f a b) <= (d * (b - a + 2))%:E)%E.
Proof.
move=> hK hab hd hf hg hKfg hfg.
pose F := fun x : E 1%N => f (prj x).
pose G := fun x : E 1%N => g (prj x).
have hFL := @indecomposable_path_local R n f 1 hf.
have hGL := @indecomposable_path_local R n g 1 hg.
pose T := seg 1%N (emb a) (emb b).
have hNormal := @indecomposable_segment_normal R h2 1%N (emb a) (emb b).
pose hFlat := @current_normal_original_flat R h2 1%N 1%N (Fu 1%N) (hFu 1%N)
  T hNormal.
have hSigma := @norm_class_zero_constant R (E 1%N) R^o (N 1%N)
  (fun t : R^o => `|t|) (@scalar_absolute_value_norm R) (Fu 1%N) 1
  (hFu 1%N).
have hB := @current_lipschitz_affine_positive_flat_bound R h2 1%N n
  (Fu 1%N) (Fu n) (hFu 1%N) (hFu n) F G (fun _ _ => Logic.I)
  (fun _ _ => Logic.I) hFL hGL (fun _ => 1) hSigma
  (indecomposable_path_majorant hf) (indecomposable_path_majorant hg)
  0%N T hNormal (fun _ _ _ _ => Logic.I).
have hS x : spt 1%N 1%N T x -> a <= prj x <= b.
  move=> hx.
  have := @indecomposable_segment_convex_support R h2 1%N (emb a) (emb b)
    [set y | a <= prj y <= b] (@indecomposable_interval_convex R a b) _ _
    x hx.
  apply.
  - by rewrite /= euclidean_one_embedK lexx hab.
  - by rewrite /= euclidean_one_embedK lexx hab.
rewrite /indecomposable_path.
rewrite (@indecomposable_curve_value R h2 n G a b hGL hFlat).
rewrite (@indecomposable_curve_value R h2 n F a b hFL hFlat).
apply: le_trans _ (le_trans hB _).
  apply: (@current_flat_compact_monotone R h2 n 1%N (Fu n) (hFu n) _ K).
  move=> y /= [t [x [ht [hx <-]]]].
  have [hKf hKg] := hKfg (prj x) (hS x hx).
  have /andP [ht0 ht1] := ht.
  exact: hK.
have hMT : M 1%N 1%N T = (b - a)%:E.
  rewrite /T indecomposable_segment_mass.
  by rewrite indecomposable_project_norm !euclidean_one_embedK ger0_norm
    // subr_ge0.
pose mB := fine (M 1%N 0%N (bd 1%N 0%N T)).
have hMB : M 1%N 0%N (bd 1%N 0%N T) = mB%:E.
  rewrite /mB fineK // ge0_fin_numE; last exact: current_mass_nonnegative.
  rewrite /T indecomposable_segment_boundary.
  apply: le_lt_trans (current_mass_subadditive _ _) _.
  rewrite current_mass_negate.
  have [_ h1] := @dirac_current_finite_mass R h2 1%N (Fu 1%N) (hFu 1%N)
    (emb b) Logic.I.
  have [_ h3] := @dirac_current_finite_mass R h2 1%N (Fu 1%N) (hFu 1%N)
    (emb a) Logic.I.
  exact: lte_add_pinfty h1 h3.
have hmB : mB <= 2.
  have : (M 1%N 0%N (bd 1%N 0%N T) <= 2%:E)%E.
    rewrite /T indecomposable_segment_boundary.
    apply: le_trans (current_mass_subadditive _ _) _.
    rewrite current_mass_negate.
    have [h1 _] := @dirac_current_finite_mass R h2 1%N (Fu 1%N) (hFu 1%N)
      (emb b) Logic.I.
    have [h3 _] := @dirac_current_finite_mass R h2 1%N (Fu 1%N) (hFu 1%N)
      (emb a) Logic.I.
    by have := leeD h1 h3; rewrite -EFinD.
  by rewrite hMB lee_fin.
have hmB0 : 0 <= mB.
  by have := current_mass_nonnegative (bd 1%N 0%N T); rewrite hMB lee_fin.
have hI1 := @current_original_variation_bounded_integral R h2 1%N 1%N
  (Fu 1%N) (hFu 1%N) T hNormal.1.1 (b - a) d
  (fun x : current_domain R 1%N (Fu 1%N) =>
    N n (G (set_val x) - F (set_val x)) * (fun _ => 1) (set_val x) ^+ 1)
  hMT.
have hI0 := @current_original_variation_bounded_integral R h2 1%N 0%N
  (Fu 1%N) (hFu 1%N) (bd 1%N 0%N T) hNormal.1.2 mB d
  (fun x : current_domain R 1%N (Fu 1%N) =>
    N n (G (set_val x) - F (set_val x)) * (fun _ => 1) (set_val x) ^+ 0)
  hMB.
have hd1 (x : current_domain R 1%N (Fu 1%N)) :
    spt 1%N 1%N T (set_val x) ->
    N n (G (set_val x) - F (set_val x)) * (fun _ => 1) (set_val x) ^+ 1
      <= d.
  by move=> hx; rewrite expr1 mulr1; exact: hfg _ (hS _ hx).
have hd0 (x : current_domain R 1%N (Fu 1%N)) :
    spt 1%N 0%N (bd 1%N 0%N T) (set_val x) ->
    N n (G (set_val x) - F (set_val x)) * (fun _ => 1) (set_val x) ^+ 0
      <= d.
  move=> hx; rewrite expr0 mulr1; apply: hfg; apply: hS.
  exact: (@current_boundary_support_subset R h2 1%N 0%N (Fu 1%N) (hFu 1%N)
    T _ hx).
apply: le_trans (leeD (hI1 hd1) (hI0 hd0)) _.
rewrite -EFinD lee_fin.
have : d * mB <= d * 2 := ler_wpM2l hd hmB.
lra.
Qed.

(** Source for [indecomposable_path_test_bound]: |g#[a, b](phi) -
    f#[a, b](phi)| <= delta (b - a + 2) F_K(phi) under the hypotheses
    of [indecomposable_path_flat_bound], Federer 4.1.12, p. 367
    (F_K(T) = sup{T(phi) : F_K(phi) <= 1}), applied in 4.2.25,
    p. 421. *)
Lemma indecomposable_path_test_bound (K : Index) (f g : R -> E n)
    (a b d : R) (phi : DT) :
  is_inner_convex (smooth_compact_carrier K) -> a <= b -> 0 <= d ->
  plip f 1 -> plip g 1 ->
  (forall t, a <= t <= b ->
    smooth_compact_carrier K (f t) /\ smooth_compact_carrier K (g t)) ->
  (forall t, a <= t <= b -> N n (g t - f t) <= d) ->
  `|action (path g a b) phi - action (path f a b) phi| <=
    d * (b - a + 2) * Flat K phi.
Proof.
move=> hK hab hd hf hg hKfg hfg.
have hB := indecomposable_path_flat_bound hK hab hd hf hg hKfg hfg.
have hFin : (FK K (path g a b - path f a b) < +oo)%E.
  exact: le_lt_trans hB (ltry _).
have [c [hc hValue]] := @current_flat_dual_finite_value R h2 n 1%N (Fu n)
  (hFu n) K (action (path g a b - path f a b)) hFin.
have hAct := @current_flat_dual_finite_bound R h2 n 1%N (Fu n) (hFu n) K
  (action (path g a b - path f a b)) c hValue phi.
have hDiff : action (path g a b - path f a b) phi =
    action (path g a b) phi - action (path f a b) phi.
  change (current_point_evaluation phi (path g a b - path f a b) =
    current_point_evaluation phi (path g a b) -
    current_point_evaluation phi (path f a b)).
  exact: linearB.
rewrite hDiff in hAct.
apply: le_trans hAct _.
apply: ler_wpM2r.
  exact: real_seminorm_nonnegative
    (@current_flat_test_is_seminorm R h2 n 1%N (Fu n) (hFu n) K) phi.
by move: hB; rewrite /current_flat_norm hValue lee_fin.
Qed.
End IndecomposableCurveFlatBound.
