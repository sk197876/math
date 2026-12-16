(** Menne (2012), proof of Lemma 5.7(7), pp. 30–32: the coarea estimate

      (1 − mδ^2) ‖V‖(C(T, a, ρ, δ_4 ρ) ∩ p^{-1}[W])
        ≤ ‖V‖(B_{a,ρ} ∩ p^{-1}[W]) + Q L^m(X_1 ∩ W) + (Q − 1) L^m(X_2 ∩ W)

    for every subset W of R^m, and the estimate
    L^m(p[B_{a,ρ}]) ≤ H^m(B_{a,ρ}) ≤ ‖V‖(B_{a,ρ}), for a ∈ C(T, 0, r, h),
    0 < ρ ≤ r − |p(a)| and |q(a)| + δ_4 ρ ≤ h; here B_{a,ρ} =
    C(T, a, ρ, δ_4 ρ) ∩ B ([menne_local_bad_set]).

    The coarea estimate is Codex's [menne_defect_coarea_all_bases] applied
    to the varifold V⌞K over the compact ball K = B(a, 3ρ/2) ⊂ U, which is
    an integral varifold in R^n with weight ‖V‖⌞K
    ([allard_local_integral_cut]). The points of C(T, a, ρ, δ_4 ρ) ∖ B are
    good points in the sense of that theorem, for the radius ρ/32, the
    tilt threshold δ and the zero variation measure: the balls B(z, s)
    with 0 < s < ρ/16 lie in K, the densities of ‖V‖⌞K and ‖V‖ agree at
    z, and the integrand |S − T| of Codex's tilt measure (operator norm)
    is bounded by the Hilbert–Schmidt norm of S − T, the integrand of
    [menne_local_tilt] (Allard 2.2). By 3.14 and the definitions of X_1
    and X_2, for L^m almost all x ∈ B(p(a), ρ) the sum of the densities
    over the fibre of C(T, a, ρ, δ_4 ρ) ∖ B_{a,ρ} at x is at most Q if
    x ∈ X_1 and at most Q − 1 if x ∈ X_2, because that fibre is contained
    in A(x).

    Divergences. Menne derives the coarea estimate from the measure ν with
    ν(Z) = ∫_Z J_m(p|S) dV(z, S) and the coarea formula; that argument is
    the content of Codex's theorem. The estimate is stated with
    X_1 ∩ B(p(a), ρ) ∩ W and X_2 ∩ B(p(a), ρ) ∩ W in place of X_1 ∩ W and
    X_2 ∩ W, which gives a slightly stronger inequality. The measurability
    of X_1 and X_2 and the identity L^m(N) = 0 (5.7(1)) and the Borel
    measurability of B (5.7(2)) are hypotheses. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness NormMetric Hom EuclideanProjectionMetric EuclideanProjectionSpace
  EuclideanOrthogonalInvariantMeasures OrthogonalInjectionSpaces MetricSubsetBackground
  EuclideanLebesgueDimensions EuclideanClosedBallCompact EuclideanHausdorffLebesgue
  EuclideanHomOperator EuclideanRectangularAdjoint MetricClosedBalls CoveringFamilyUP
  MetricDensities PartialFunctionUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureFiniteClosure MeasurePushforward MeasureDensity MeasureDensityUP MeasureSubsetIntegral
  MeasureUpperIntegralMonotone PartialZeroExtension SummableRealFunctionUP RadonMeasureUP
  BorelRegularMeasureUP TopologicalBorel BorelFamilyBasic CharacteristicFunctionSealed
  CharacteristicFunctionUP MappingMultiplicity NonnegativeSum NonnegativeSumSupport
  HausdorffMeasure HausdorffLipschitzImages LipschitzUP RealPower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardLocalIntegralCut AllardCompactnessStatement
  AllardLocalFirstVariation AllardHomInnerProduct AllardLocalWeightRegularity.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.
From Menne2012 Require Import UniversalMeasurability BadFibreRegions Lemma57Statement
  ProjectionPairGeometry Lemma57Geometry FibreDensityMeasurability NaturalFibreMultiplicity
  ApproximationBadSet DefectGoodRegionJacobian DefectCoareaAllBases.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [measure_with_density_total_mono]: Federer 2.4.10, p. 85,
    and 2.4.2, p. 81: if f ≤ g on A, then
    (μ ⌞ f)(A) ≤ (μ ⌞ g)(A) for real valued f and g. Supporting lemma. *)
Lemma measure_with_density_total_mono (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (f g : X -> R) (A : set X) :
  is_measure mu -> (forall x, A x -> f x <= g x) ->
  (measure_with_density mu (real_total_integrand f) A <=
    measure_with_density mu (real_total_integrand g) A)%E.
Proof.
move=> measure_mu fg.
rewrite (measure_with_density_laws mu _ A) (measure_with_density_laws mu _ A).
apply: (measure_upper_integral_monotone measure_mu).
apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu)).
move=> x _; case: (pselect (A x))=> [Ax | notA].
  exists (f x)%:E, (g x)%:E; split.
    by apply/(partial_function_zero_extension_on _ _ _ Ax); exact/real_total_integrand_graph.
  split; last by rewrite lee_fin fg.
  by apply/(partial_function_zero_extension_on _ _ _ Ax); exact/real_total_integrand_graph.
exists 0%E, 0%E; split; first exact/(partial_function_zero_extension_off _ _ _ notA).
by split=> //; exact/(partial_function_zero_extension_off _ _ _ notA).
Qed.

Section Lemma57Coarea.
Variables (R : realType) (m k Q : nat).
Local Notation E := (R_n R (m + k)).
Local Notation P := (@euclidean_inner_productP R (m + k)).
Local Notation X := (inner_metric_space P).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm P)).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N := (inner_norm P).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Nk := (inner_norm (@euclidean_inner_productP R k)).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation GB := (grassmann_bundle R (m + k) m).
Local Notation pi := (@grassmann_bundle_point R (m + k) m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation Ball := (@metric_closed_ball R _).
Local Notation chi := (@CharacteristicFunction.value R Xm).
Variables (r : R) (h : \bar R) (T : G) (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Local Notation Tm := (set_val T : Hom E E).
Local Notation C := (menne_cylinder T 0 r h).
Local Notation U := (menne_ball_union C (2 * r)).
Local Notation Loc := (@metric_subset R GB (pi @^-1` U)).
Variables (V : set Loc -> \bar R) (delta : R).
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (m + k) m U V).
Local Notation tilt := (menne_local_tilt T V).
Local Notation B := (menne_3_15_bad_set mu variation tilt C r delta).
Local Notation A := (C `\` B).
Local Notation X1 := (menne2012_X1 mu p A r Q).
Local Notation X2 := (menne2012_X2 mu p A r Q).
Local Notation pm := (fun z : X => (p z : Xm)).
Hypotheses (Q_pos : (0 < Q)%N) (projections : menne_3_14_projections T p q)
  (integral_V : is_local_integral_varifold V) (delta_pos : 0 < delta).
Variables (delta4 : R) (a : X) (rho : R).
Hypotheses (delta4_range : 0 <= delta4 <= 1) (C_a : C a) (rho_pos : 0 < rho)
  (rho_r : rho <= r - Nm (p a)) (height : ((Nk (q a) + delta4 * rho)%:E <= h)%E).
Local Notation Ca := (menne_cylinder T a rho (delta4 * rho)%:E).
Local Notation base := (metric_closed_ball (p a : Xm) rho).
Local Notation Baro := (menne_local_bad_set B Ca).
Local Notation K := (metric_closed_ball a (3 * rho / 2)).
Local Notation VK := (allard_local_base_cut V K).
Local Notation muK := (varifold_weight VK).

Local Lemma rho_gt0 : 0 < rho.
Proof. exact: rho_pos. Qed.

Local Lemma rho_bound : rho <= r - Nm (p a).
Proof. exact: rho_r. Qed.

Local Lemma delta_ge0 : 0 <= delta.
Proof. exact: ltW delta_pos. Qed.

Local Lemma rho_le_r : rho <= r.
Proof.
by apply: le_trans rho_r _; rewrite gerBl; exact: inner_norm_nonnegative.
Qed.

Local Lemma open_U : open U.
Proof. exact: menne_ball_union_open. Qed.

Local Lemma compact_K : compact K.
Proof. exact: euclidean_closed_metric_ball_compact. Qed.

Local Lemma K_U : K `<=` U.
Proof.
move=> w hw; exists a=> //; rewrite /metric_open_ball /=.
have bound : 3 * rho / 2 < 2 * r by have := rho_le_r; have := rho_gt0; lra.
exact: le_lt_trans hw bound.
Qed.

Local Lemma ball_K z s : Ca z -> s <= rho / 16 -> Ball z s `<=` K.
Proof.
move=> Ca_z s_small w hw; rewrite /metric_closed_ball /=.
apply: (menne2012_5_7_cylinder_ball projections delta4_range (ltW rho_pos) Ca_z).
by apply: le_trans s_small; exact: hw.
Qed.

Local Lemma Ca_K : Ca `<=` K.
Proof.
move=> z Ca_z; apply: (ball_K Ca_z (s := 0)).
  by rewrite divr_ge0 // ltW // rho_gt0.
by rewrite /metric_closed_ball /= mdistxx.
Qed.

Local Lemma Ca_C : Ca `<=` C.
Proof. exact: (menne2012_5_7_cylinder_sub projections rho_r height). Qed.

Local Lemma Ca_A : Ca `\` Baro `<=` A.
Proof. by move=> z [Ca_z not_Baro]; split; [exact: Ca_C | move=> Bz; apply: not_Baro]. Qed.

Local Lemma is_V : allard_local_varifold V.
Proof. exact: integral_V.1. Qed.

Local Lemma varifold_VK : is_varifold VK.
Proof. exact: (allard_local_base_cut_varifold is_V compact_K K_U). Qed.

Local Lemma muK_agree S : S `<=` K -> muK S = mu S.
Proof.
move=> sub_S; rewrite allard_local_base_cut_weight; congr mu.
by apply/seteqP; split=> x; [case | move=> hx; split=> //; exact: sub_S].
Qed.

Local Lemma muK_finite S : S `<=` K -> (muK S < +oo)%E.
Proof.
have [measure_K radon_K] := allard_3_1 varifold_VK.
move=> sub_S; apply: le_lt_trans (radon_compact_finite radon_K compact_K).
exact: (measure_mono measure_K).
Qed.

Local Lemma densities_agree z : Ca z ->
  upper_metric_density m muK z = upper_metric_density m mu z /\
  lower_metric_density m muK z = lower_metric_density m mu z.
Proof.
move=> Ca_z; apply: (metric_densities_local_congr m (d := rho / 16)).
  by rewrite divr_gt0.
move=> s /andP [_ s_small]; apply: muK_agree; apply: ball_K Ca_z _.
exact: ltW.
Qed.

(** Source for [menne2012_5_7_tilt_transfer]: Menne (2012), proof of
    5.7(7), p. 30, and Allard 2.2, p. 422: for S ⊂ K the tilt measure of
    V⌞K with the operator norm |S − T| is at most
    ∫_{S × G(n, m)} |S − T| dV(ξ, S) with the Hilbert–Schmidt norm, which
    is [menne_local_tilt]. Supporting lemma. *)
Lemma menne2012_5_7_tilt_transfer (S : set X) :
  S `<=` K -> (menne_defect_tilt_measure p VK S <= tilt S)%E.
Proof.
move=> sub_S.
rewrite /menne_defect_tilt_measure /menne_local_tilt /menne_tilt_measure.
rewrite /varifold_weight /measure_pushforward.
rewrite (allard_local_base_cut_density_agreement _ is_V compact_K K_U).
  apply: measure_with_density_total_mono.
    have [measure_V _] := is_V.
    exact: measure_pushforward_is_measure.
  move=> z _; rewrite /menne_defect_plane_tilt /menne_tilt_weight.
  rewrite (menne_projection_orthogonal projections).2.
  exact: (allard_2_2_norm_comparison P P (@coordinate_basisP R (m + k)) _).1.
by move=> z hz; exact: sub_S.
Qed.

Local Lemma fine_bound (x : \bar R) (c : R) : 0 <= c -> (x <= c%:E)%E -> fine x <= c.
Proof. by case: x=> [x||] //= c0; rewrite lee_fin. Qed.

(** Source for [menne2012_5_7_good_points]: Menne (2012), proof of
    5.7(7), p. 30: the points of C(T, a, ρ, δ_4 ρ) ∖ B_{a,ρ} are good
    points of V⌞K for the radius ρ/32, the zero variation measure and the
    tilt threshold δ in the sense of Codex's coarea theorem. Supporting
    lemma. *)
Lemma menne2012_5_7_good_points :
  Ca `\` Baro `<=` menne_approximation_good_set muK (fun _ => 0%E)
    (menne_defect_tilt_measure p VK) m Ca (rho / 32) delta.
Proof.
move=> z [Ca_z not_Baro]; split=> // -[_ [positive [s [s_range witness]]]].
have [s_pos s_lt] : 0 < s /\ s < rho / 16.
  by move/andP: s_range=> [s0 s1]; split=> //; lra.
have ball_sub := ball_K Ca_z (ltW s_lt).
have [upper_eq _] := densities_agree Ca_z.
rewrite upper_eq in positive.
apply: not_Baro; split=> //; split; first exact: Ca_C.
split=> //.
case: witness=> [variation_bad | tilt_bad].
  exfalso; move: variation_bad; rewrite /menne_variation_bad_ball /= ltNge=> /negP; apply.
  by apply: mulr_ge0; [exact: delta_ge0 | exact: real_power_nonnegative].
right; exists s; split.
  by rewrite s_pos /=; have := rho_le_r; lra.
rewrite ltNge; apply/negP=> tilt_good.
move: tilt_bad; rewrite /menne_tilt_bad_ball ltNge=> /negP; apply.
have finite_mu : mu (Ball z s) \is a fin_num.
  rewrite ge0_fin_numE; last exact: (measure_nonnegative (allard_local_weight_is_measure is_V)).
  by rewrite -(muK_agree ball_sub); exact: muK_finite.
rewrite (muK_agree ball_sub).
apply: fine_bound.
  apply: mulr_ge0; first exact: delta_ge0.
  by apply: fine_ge0; exact: (measure_nonnegative (allard_local_weight_is_measure is_V)).
apply: le_trans (menne2012_5_7_tilt_transfer ball_sub) _.
apply: le_trans tilt_good _.
by rewrite -{1}(fineK finite_mu).
Qed.

Local Lemma base_ball : base `<=` Ball (0 : Xm) r.
Proof.
move=> y hy; rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
have hy' : Nm (y - p a) <= rho by move: hy; rewrite /metric_closed_ball /= inner_metric_distanceE
  euclidean_normB.
have := euclidean_norm_triangle (y - p a) (p a); rewrite subrK=> tri.
apply: le_trans tri _; rewrite -lerBrDr; apply: le_trans hy' _.
exact: rho_bound.
Qed.

Local Lemma fibre_sum_bound (y : Xm) :
  (forall z, menne2012_fibre p A y z -> menne2012_natural_density mu z) ->
  (menne_natural_fibre_sum R pm (Ca `\` Baro) (@menne_natural_density_value R XN muK m) y <=
    nonnegative_sum (menne2012_fibre p A y) (upper_metric_density m mu))%E.
Proof.
move=> natural; rewrite /menne_natural_fibre_sum.
have -> : nonnegative_sum (mapping_fibre pm (Ca `\` Baro) y)
    (fun z => ((@menne_natural_density_value R XN muK m z)%:R)%:E) =
    nonnegative_sum (mapping_fibre pm (Ca `\` Baro) y) (upper_metric_density m mu).
  apply: nonnegative_sum_ext=> z [D_z pz].
  have [j [upper_j lower_j]] := natural z (conj (Ca_A D_z) pz).
  have [upper_eq lower_eq] := densities_agree D_z.1.
  rewrite (@menne_natural_density_valueE R XN muK m z j) ?upper_j //.
  change (upper_metric_density m muK z = (j%:R)%:E /\
    lower_metric_density m muK z = (j%:R)%:E).
  by rewrite upper_eq lower_eq.
by apply: nonnegative_sum_subset=> z [D_z pz]; split; [exact: Ca_A | exact: pz].
Qed.

Local Lemma chi_values (S : set Xm) y : (S y -> chi S y = 1) /\ (~ S y -> chi S y = 0).
Proof.
have laws := CharacteristicFunction.laws R S.
by split=> hy; [exact: characteristic_on_set laws y hy | exact: characteristic_off_set laws y hy].
Qed.

Local Lemma chi_ge0 (S : set Xm) y : 0 <= chi S y.
Proof.
have [on off] := chi_values S y.
by case: (pselect (S y))=> [/on | /off] ->.
Qed.

(** Source for [menne2012_5_7_coarea]: Menne (2012), proof of 5.7(7),
    pp. 30–31: the coarea estimate
    (1 − mδ^2) ‖V‖(C(T, a, ρ, δ_4 ρ) ∩ p^{-1}[W]) ≤ ‖V‖(B_{a,ρ} ∩ p^{-1}[W])
      + Q L^m(X_1 ∩ B(p(a), ρ) ∩ W) + (Q − 1) L^m(X_2 ∩ B(p(a), ρ) ∩ W)
    for every W ⊂ R^m, from Codex's [menne_defect_coarea_all_bases] for
    V⌞B(a, 3ρ/2). *)
Theorem menne2012_5_7_coarea :
  0 < 1 - m%:R * delta ^+ 2 -> borel_set B ->
  menne_universally_measurable R X1 -> menne_universally_measurable R X2 ->
  Leb (menne2012_N mu p A r Q) = 0%E ->
  forall W : set Xm,
    ((1 - m%:R * delta ^+ 2)%:E * mu (Ca `&` pm @^-1` W) <=
      mu (Baro `&` pm @^-1` W) + (Q%:R)%:E * Leb (X1 `&` base `&` W) +
        (Q%:R - 1)%:E * Leb (X2 `&` base `&` W))%E.
Proof.
move=> coefficient_pos borel_B measurable_X1 measurable_X2 null_N W.
have [p_orth T_eq] := menne_projection_orthogonal projections.
pose p' : orthogonal_projection_metric_space R (m + k) m := exist _ p (mem_set p_orth).
have P_p : hom_of_linear (euclidean_projection_linear p') = p := hom_of_asK p.
have measure_L := euclidean_lebesgue_is_measure R m.
have closed_L (S : set Xm) : closed S -> measure_measurable Leb S.
  move=> closed_S.
  exact: (borel_regular_borel_measurable measure_L (euclidean_lebesgue_borel_regular R m)
    (closed_borel_set closed_S)).
have base_L := closed_L _ (@metric_closed_ball_closed R Xm (p a) rho).
have full_L : measure_measurable Leb (X1 `&` base).
  apply: (measure_measurable_intersection measure_L) base_L.
  exact: measurable_X1 measure_L closed_L.
have short_L : measure_measurable Leb (X2 `&` base).
  apply: (measure_measurable_intersection measure_L) base_L.
  exact: measurable_X2 measure_L closed_L.
have borel_Ca : borel_set Ca.
  exact: (closed_borel_set (@menne_cylinder_closed R m k T p q projections a rho (delta4 * rho))).
have borel_Baro : borel_set Baro.
  exact: (borel_family_binary_intersection (borel_sets_family X) borel_Ca borel_B).
have Baro_Ca : Baro `<=` Ca by move=> z [].
have image_base : [set pm x | x in Ca] `<=` base.
  move=> _ [z Ca_z <-].
  have [hp _] := (menne_cylinder_projections projections a z rho (delta4 * rho)%:E).1 Ca_z.
  by rewrite /metric_closed_ball /= (menne_projection_distanceE p q a z).1.
have good : Ca `\` Baro `<=` menne_approximation_good_set muK (fun _ => 0%E)
    (menne_defect_tilt_measure (hom_of_linear (euclidean_projection_linear p')) VK)
    m Ca (rho / 32) delta.
  by rewrite P_p; exact: menne2012_5_7_good_points.
have fibre : measure_almost_everywhere_on Leb base [set y |
    (menne_natural_fibre_sum R pm (Ca `\` Baro) (@menne_natural_density_value R XN muK m) y <=
      ((Q%:R : R) * chi (X1 `&` base) y + ((Q%:R : R) - 1) * chi (X2 `&` base) y)%:E)%E].
  rewrite /measure_almost_everywhere_on; apply/eqP; rewrite eq_le measure_nonnegative // andbT.
  rewrite -null_N; apply: (measure_mono measure_L)=> y [base_y not_bound].
  split; first exact: base_ball.
  have Q1 : 0 <= (Q%:R : R) - 1 by rewrite subr_ge0 ler1n.
  move=> covered; apply: not_bound; rewrite /=.
  have [X1y | notX1] := pselect (X1 y).
    have [_ [sum_Q natural]] := X1y.
    apply: le_trans (fibre_sum_bound natural) _; rewrite sum_Q lee_fin.
    rewrite ((chi_values (X1 `&` base) y).1 (conj X1y base_y)) mulr1 lerDl.
    exact: mulr_ge0 Q1 (chi_ge0 _ _).
  have X2y : X2 y by case: covered.
  have [_ [sum_Q natural]] := X2y.
  apply: le_trans (fibre_sum_bound natural) _; apply: le_trans sum_Q _; rewrite lee_fin.
  rewrite ((chi_values (X1 `&` base) y).2 (fun h => notX1 h.1)) mulr0 add0r.
  by rewrite ((chi_values (X2 `&` base) y).1 (conj X2y base_y)) mulr1.
have integral_VK : is_integral_varifold VK.
  exact: (allard_local_integral_cut open_U compact_K K_U integral_V).
have rho32 : 0 < rho / 32 by rewrite divr_gt0 // rho_gt0.
have coarea := @menne_defect_coarea_all_bases R m (m + k) p' VK (fun _ => 0%E) Ca (rho / 32)
  delta Q Ca Baro K base (X1 `&` base) (X2 `&` base) (leq_addr k m) integral_VK Q_pos rho32
  delta_ge0 coefficient_pos borel_Ca borel_Baro Baro_Ca Ca_K compact_K good image_base
  (@euclidean_closed_metric_ball_compact R m (p a) rho) full_L short_L (fun y h => h.2)
  (fun y h => h.2) fibre W.
have coarea' : ((1 - m%:R * delta ^+ 2)%:E * muK (Ca `&` pm @^-1` W) <=
    muK (Baro `&` pm @^-1` W) + (Q%:R)%:E * Leb (X1 `&` base `&` W) +
      (Q.-1%:R)%:E * Leb (X2 `&` base `&` W))%E := coarea.
rewrite !muK_agree in coarea'.
all: try (by move=> z [hz _]; apply: Ca_K; first [exact: hz | exact: hz.1]).
by rewrite -subn1 natrB // in coarea'.
Qed.

(** Source for [menne2012_5_7_bad_projection]: Menne (2012), proof of
    5.7(7), p. 32: L^m(p[B_{a,ρ}]) ≤ H^m(B_{a,ρ}) ≤ ‖V‖(B_{a,ρ}), since p
    is Lipschitzian with Lip p ≤ 1 (Federer 2.10.11) and Θ^{*m}(‖V‖, z) > 0
    for z ∈ B_{a,ρ} ([allard_integral_hausdorff_weight_bound] for
    V⌞B(a, 3ρ/2)). *)
Theorem menne2012_5_7_bad_projection : (Leb (pm @` Baro) <= mu Baro)%E.
Proof.
have integral_VK : is_integral_varifold VK.
  exact: (allard_local_integral_cut open_U compact_K K_U integral_V).
have [measure_K radon_K] := allard_3_1 varifold_VK.
have finite_K : (muK setT < +oo)%E.
  have -> : muK setT = muK K by rewrite !allard_local_base_cut_weight setTI setIid.
  exact: (radon_compact_finite radon_K compact_K).
have positive z : Baro z -> (0 < upper_metric_density m muK z)%E.
  by move=> [Ca_z Bz]; rewrite (densities_agree Ca_z).1; exact: Bz.2.1.
have HB := allard_integral_hausdorff_weight_bound integral_VK finite_K positive.
have Baro_K : Baro `<=` K by move=> z [Ca_z _]; exact: Ca_K.
rewrite (muK_agree Baro_K) in HB.
have lip : is_metric_lipschitz_bound setT pm 1.
  split=> // x y _ _; rewrite mul1r; exact: (menne_projection_distance projections x y).1.
have image := @hausdorff_lipschitz_image_bound R X Xm pm 1 m lip Baro.
rewrite expr1n mul1e in image.
rewrite -(euclidean_hausdorff_spherical_lebesgue _).1.
exact: le_trans image HB.
Qed.

End Lemma57Coarea.
