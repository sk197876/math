(** Menne (2010), Lemma 3.15(2), p. 390: the sets A and B are Borel
    sets. The proof in the paper says only that A and B are Borel sets.

    The bad set B of [menne_3_15_bad_set] compares extended real values of
    μ, ‖δμ‖ and the tilt measure on closed balls B̄_ρ(x), x ∈ C(T, a, r, h),
    0 < ρ < 2r. Menne (2012), 3.14(2), has the same assertion; its Borel
    proof [menne_bad_good_sets_borel] (ApproximationBadSet.v) compares the
    real parts and requires three measures which are Borel regular and
    finite on bounded sets. Here μ has this property because U is open and
    μ(U) < ∞. The measures ‖δμ‖ and the tilt measure are only finite on the
    compact subsets of U. They are therefore replaced on each closed ball
    D = B̄_{t + 2s}(c) ⊂ U by measures of the varifold V cut to D: the total
    first variation of the cut, restricted to the open ball U(c, t + 2s),
    and the tilt measure of the cut, which is a Radon measure. The two agree
    with ‖δμ‖ and the tilt measure on subsets of U(c, t + 2s). The set B is
    the union of the Borel sets of [menne_bad_good_sets_borel] for the
    cylinder pieces C ∩ B̄_t(c) and the radius bound 2s, where c runs
    through a countable dense subset of R^{n+m}, t = r/(j+3) and
    s = r(1 − 1/(j+2)), j ∈ N. On these pieces the bad balls of radius less
    than 2s lie in U(c, t + 2s), where all values are finite and the real
    and extended real comparisons agree.

    Hypotheses. The assertion uses that μ is an integral varifold in U
    with locally bounded first variation, μ(U) < ∞ (from the hypothesis
    μ(U) ≤ M ω_n r^n of 3.15), n > 0, ε_1 > 0 and r > 0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets cardinality
  functions reals constructive_ereal topology normedtype num_normedtype
  pseudometric_normed_Zmodule normed_module subtype_topology.
From mathcomp Require Import lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates Hom
  HomInner HomSpaceTopology InnerMetric InnerNorm InnerNormedTopology MetricSubsetBackground
  MetricClosedBalls CoveringFamilyUP CoveringFamilyLaws MeasureUP MeasureBasic
  MeasureRestriction MeasureDensity MeasurePushforward SummableRealFunctionUP RadonMeasureUP
  ContinuousRadonDensity RadonProperPushforward BorelRegularMeasureUP BorelRegularRestriction
  MeasureDerivationContext TopologicalBorel BorelFamilyBasic EuclideanClosedBallCompact
  EuclideanMetricSeparability MetricDensities ExtendedPositivePower RealPower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardFirstVariationFunctional AllardLocalFirstVariation AllardFirstVariationDerivative
  AllardCompactnessStatement AllardLocalWeightRegularity AllardImageVarifoldMaps
  AllardImageVarifoldConstruction.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.
From Menne2012 Require Import ApproximationBadSet ProjectionPairGeometry Lemma57Geometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TiltRadon.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation H := (Hom E E).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation basis := (@coordinate_basisP R (n + m)).
Local Notation Q := (hom_inner_productP P P basis).
Local Notation Y := (inner_metric_space Q).
Local Notation GB := (grassmann_bundle R (n + m) n).
Local Notation G := (projection_grassmann R (n + m) n).
Variable T : G.

Local Lemma projector_difference_continuous :
  continuous (fun z : GB => ((set_val z.2 : H) - set_val T : Y)).
Proof.
have plane : continuous (fun z : GB => (set_val z.2 : Y)).
  move=> z.
  exact: (continuous_comp (@grassmann_bundle_plane_continuous R (n + m) n z)
    (@metric_subset_inclusion_continuous R Y (orthogonal_projectors R (n + m) n) z.2)).
move=> z.
apply: (@cvgB R [the pseudoMetricNormedZmodType R of Y]).
- exact: plane z.
- exact: cvg_cst.
Qed.

(** Source for [menne_tilt_weight_continuous]: Menne (2010), p. 370: the
    function (x, S) ↦ |S − T| is continuous on G_n(R^{n+m}). Supporting
    lemma. *)
Lemma menne_tilt_weight_continuous : continuous (menne_tilt_weight T : GB -> R^o).
Proof.
apply: (continuous_function_composition projector_difference_continuous).
have hilbert_continuous : continuous (fun y : Y => (`|y| : R^o)).
  exact: norm_continuous.
exact hilbert_continuous.
Qed.

(** Source for [menne_tilt_measure_derivation]: Federer 2.9.1, p. 152,
    with 2.2.5 and 2.4.10: for a varifold W in R^{n+m}, the measure
    A ↦ ∫_{A × G(n+m, n)} |S − T| dW(x, S) is a Radon measure, hence Borel
    regular and finite on bounded sets. Supporting lemma. *)
Lemma menne_tilt_measure_derivation (W : set GB -> \bar R) :
  is_varifold W -> is_derivation_measure (menne_tilt_measure T W).
Proof.
move=> [measure_W radon_W].
have nonnegative z : 0 <= menne_tilt_weight T z by exact: inner_norm_nonnegative.
have measure_density := @measure_with_density_is_measure R GB W measure_W _
  (@continuous_radon_density_nonnegative R GB W measure_W _ nonnegative).
have radon_density :
    is_radon_measure (measure_with_density W (real_total_integrand (menne_tilt_weight T))).
  apply: (@continuous_radon_density_radon R GB W measure_W radon_W _
    menne_tilt_weight_continuous nonnegative (@grassmann_bundle_closed_layer R (n + m) n)
    (@grassmann_bundle_open_layer R (n + m) n)
    (@grassmann_bundle_closed_layer_compact R (n + m) n)
    (@grassmann_bundle_open_layer_open R (n + m) n)).
  - move=> j z hz; exact: ltW.
  - move=> z hz; have [j _ hj] := @grassmann_bundle_open_layer_cover R (n + m) n z hz.
    by exists j => //; exact: ltW.
  - exact: (@grassmann_bundle_open_layer_cover R (n + m) n).
apply: radon_derivation_measure.
- exact: measure_pushforward_is_measure.
- exact: (proper_continuous_radon_pushforward measure_density radon_density
    (@euclidean_metric_hausdorff R (n + m)) (@euclidean_metric_locally_compact R (n + m))
    (@grassmann_bundle_point_continuous R (n + m) n)
    (@grassmann_bundle_point_proper R (n + m) n)).
Qed.

End TiltRadon.

Section BadBallComparison.
Variables (R : realType) (X : metricType R).
Local Notation Ball := (@metric_closed_ball R X).

(** Source for [menne_derivation_ball_finite]: Federer 2.9.1, p. 152:
    a measure of the class M is finite on closed balls. Supporting
    lemma. *)
Lemma menne_derivation_ball_finite (psi : set X -> \bar R) (x : X) (rho : R) :
  is_derivation_measure psi -> 0 <= rho -> psi (Ball x rho) \is a fin_num.
Proof.
move=> hpsi hrho.
rewrite (ge0_fin_numE (measure_nonnegative (derivation_measure_law hpsi) _)).
exact: (derivation_measure_bounded_finite hpsi (covering_closed_ball_bounded x hrho)).
Qed.

(** Source for [menne_bad_ball_witnessE]: Menne (2010), Lemma 3.15,
    p. 390, and Menne (2012), Lemma 3.14, p. 16: if μ(B̄_ρ(x)), ν(B̄_ρ(x))
    and τ(B̄_ρ(x)) are finite, the real comparisons of
    [menne_bad_ball_witness] agree with the extended real comparisons
    of [menne_3_15_bad_set]. Supporting lemma. *)
Lemma menne_bad_ball_witnessE (mu nu tau : set X -> \bar R) (k : nat) (gamma : R)
    (x : X) (rho : R) :
  mu (Ball x rho) \is a fin_num -> nu (Ball x rho) \is a fin_num ->
  tau (Ball x rho) \is a fin_num ->
  menne_bad_ball_witness mu nu tau k gamma x rho <->
  ((gamma%:E * extended_positive_power (mu (Ball x rho)) (1 - k%:R^-1) <
      nu (Ball x rho))%E \/
    (gamma%:E * mu (Ball x rho) < tau (Ball x rho))%E).
Proof.
move=> fmu fnu ftau.
rewrite /menne_bad_ball_witness /menne_variation_bad_ball /menne_tilt_bad_ball.
rewrite -(fineK fmu) -(fineK fnu) -(fineK ftau) /=.
by rewrite -!EFinM !lte_fin.
Qed.

End BadBallComparison.

Section ApproximationBorel.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation GB := (grassmann_bundle R (n + m) n).
Local Notation pi := (@grassmann_bundle_point R (n + m) n).
Local Notation G := (projection_grassmann R (n + m) n).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation Ball := (@metric_closed_ball R X).

Variables (T : G) (p : Hom E (R_n R n)) (q : Hom E (R_n R m)) (a : X) (r : R) (h : \bar R).
Hypotheses (projections : menne_3_14_projections T p q) (r0 : 0 < r).
Local Notation Tm := (set_val T : Hom E E).
Local Notation C := (menne_cylinder T a r h).
Local Notation U := (menne_ball_union C (2 * r)).

(** Source for [menne_cylinder_borel]: Menne (2010), 3.14, p. 389: the
    cylinder C(T, a, r, h), 0 < h ≤ ∞, is a Borel set; for h < ∞ it is
    closed, and C(T, a, r, ∞) is the union of the cylinders C(T, a, r, j),
    j ∈ N. Supporting lemma. *)
Lemma menne_cylinder_borel : borel_set C.
Proof.
case: h=> [h'| |].
- exact: closed_borel_set (@menne_cylinder_closed R n m T p q projections a r h').
- have -> : menne_cylinder T a r +oo%E =
      \bigcup_(j in [set: nat]) menne_cylinder T a r (j%:R)%:E.
    apply/seteqP; split=> z; last by move=> [j _ [hz _]]; split=> //; exact: leey.
    move=> [hz _]; set d := N ((z - a) - Tm (z - a)).
    have d0 : 0 <= d by exact: inner_norm_nonnegative.
    exists (Num.bound d)=> //; split=> //.
    by rewrite lee_fin; exact: ltW (archi_boundP d0).
  apply: borel_set_countable_union (countableP _) _=> j _.
  exact: closed_borel_set (@menne_cylinder_closed R n m T p q projections a r j%:R).
- have -> : menne_cylinder T a r -oo%E = set0.
    by apply/seteqP; split=> z // [_]; rewrite leeNy_eq.
  exact: open_borel_set open0.
Qed.

Variables (V : set (L U) -> \bar R) (epsilon1 : R).
Hypotheses (integral_V : is_local_integral_varifold V)
  (bounded_V : menne_locally_bounded_variation V)
  (finite_U : (local_varifold_weight V U < +oo)%E) (n0 : (0 < n)%N) (epsilon1_0 : 0 < epsilon1).
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (n + m) n U V).
Local Notation tilt := (menne_local_tilt T V).
Local Notation B := (menne_3_15_bad_set mu variation tilt C r epsilon1).
Local Notation cut D := (@allard_local_base_cut R (n + m) n U V D).

Let radius (j : nat) : R := r * (1 - (j.+2)%:R^-1).
Let offset (j : nat) : R := r * (j.+3)%:R^-1.
Let D (c : X) (j : nat) : set X := Ball c (offset j + 2 * radius j).
Let O (c : X) (j : nat) : set X := metric_open_ball c (offset j + 2 * radius j).
Let var_piece (c : X) (j : nat) : set X -> \bar R :=
  measure_restrict (total_first_variation (cut (D c j))) (O c j).
Let tilt_piece (c : X) (j : nat) : set X -> \bar R := menne_tilt_measure T (cut (D c j)).
Let piece (c : X) (j : nat) : set X :=
  menne_approximation_bad_set mu (var_piece c j) (tilt_piece c j) n (C `&` Ball c (offset j))
    (radius j) epsilon1.

Let radius_bounds j : 0 < offset j /\ 0 < radius j /\ offset j + radius j < r.
Proof.
have k2 : 0 < (j.+2)%:R :> R by rewrite ltr0n.
have k3 : 0 < (j.+3)%:R :> R by rewrite ltr0n.
have inv_lt : (j.+3)%:R^-1 < (j.+2)%:R^-1 :> R by rewrite ltf_pV2 ?posrE // ltr_nat.
have inv_le1 : (j.+2)%:R^-1 <= 1 / 2 :> R.
  by rewrite -[1 / 2]invf_div divr1 lef_pV2 ?posrE // ler_nat.
split; first by rewrite /offset mulr_gt0 ?invr_gt0.
split; first by rewrite /radius mulr_gt0 // subr_gt0; apply: le_lt_trans inv_le1 _; lra.
have : r * (j.+3)%:R^-1 < r * (j.+2)%:R^-1 by rewrite ltr_pM2l.
rewrite /offset /radius mulrBr mulr1.
set u := r * (j.+3)%:R^-1; set w := r * (j.+2)%:R^-1; lra.
Qed.

Let radius_exhaustion rho : rho < 2 * r -> exists j, rho < 2 * radius j.
Proof.
move=> hrho.
have gap : 0 < 2 * r - rho by rewrite subr_gt0.
pose j := Num.bound (2 * r / (2 * r - rho)).
have hj : 2 * r / (2 * r - rho) < (j.+2)%:R.
  apply: lt_le_trans (archi_boundP _) _; first by rewrite divr_ge0 ?ltW // mulr_gt0.
  by rewrite ler_nat; exact: leqW (leqnSn _).
exists j.
have c0 : 0 < (j.+2)%:R :> R by rewrite ltr0n.
rewrite ltr_pdivrMr // in hj.
have small : 2 * r / (j.+2)%:R < 2 * r - rho.
  by rewrite ltr_pdivrMr // [X in _ < X]mulrC.
rewrite /radius mulrBr mulr1 mulrBr mulrA.
set u := 2 * r / _ in small *; lra.
Qed.

Let measure_V := (integral_V.1).
Let open_U : open U := @menne_ball_union_open R n m C (2 * r).

Let mu_derivation : is_derivation_measure mu.
Proof. exact: allard_local_weight_derivation_measure open_U measure_V finite_U. Qed.

Let piece_ball_sub c j x rho :
  Ball c (offset j) x -> 0 < rho < 2 * radius j -> Ball x rho `<=` O c j.
Proof.
move=> hx /andP [_ hrho] z hz.
have tri := metric_triangle c x z.
change (is_true (mdist c x <= offset j)) in hx; change (is_true (mdist x z <= rho)) in hz.
by change (mdist c z < offset j + 2 * radius j); lra.
Qed.

Let piece_facts c j : D c j `<=` U ->
  [/\ is_derivation_measure (var_piece c j), is_derivation_measure (tilt_piece c j) &
    forall A, A `<=` O c j -> var_piece c j A = variation A /\ tilt_piece c j A = tilt A].
Proof.
move=> sub_D.
have compact_D : compact (D c j) := @euclidean_closed_metric_ball_compact R (n + m) c _.
have is_cut := allard_local_base_cut_varifold measure_V compact_D sub_D.
have hm := total_first_variation_is_measure is_cut.
have hr := total_first_variation_borel_regular is_cut.
have open_O : open (O c j) := @metric_open_ball_open R X c _.
have interior_O : O c j `<=` interior (D c j).
  move=> y hy; apply: (filterS (_ : O c j `<=` D c j)).
    by move=> z hz; exact: ltW.
  exact: open_nbhs_nbhs.
have var_agree A : A `<=` O c j -> total_first_variation (cut (D c j)) A = variation A.
  move=> sub_A; symmetry.
  exact: (@allard_local_total_first_variationE R (n + m) n U V measure_V (D c j) A compact_D
    sub_D (subset_trans sub_A interior_O)).
split.
- constructor.
  + exact: measure_restrict_is_measure hm _.
  + exact: (borel_regular_restrict_borel hm hr (open_borel_set open_O)).
  + move=> A _; rewrite /var_piece /measure_restrict.
    apply: le_lt_trans (measure_mono hm (fun z (hz : (O c j `&` A) z) => hz.1)) _.
    rewrite var_agree //.
    have sub_OD : O c j `<=` D c j by move=> z hz; exact: ltW.
    have hv := @allard_local_total_first_variation_is_measure R (n + m) n U V measure_V.
    exact: le_lt_trans (measure_mono hv sub_OD) (bounded_V compact_D sub_D).
- exact: menne_tilt_measure_derivation.
- move=> A sub_A; split.
  + by rewrite /var_piece /measure_restrict setIidr // var_agree.
  + rewrite /tilt_piece /menne_local_tilt /menne_tilt_measure /measure_pushforward.
    apply: (allard_local_base_cut_density_agreement _ measure_V compact_D sub_D).
    by move=> z hz; change (D c j z.1); exact: ltW (sub_A _ hz).
Qed.

Let piece_witnessE c j x rho : D c j `<=` U -> Ball c (offset j) x -> 0 < rho < 2 * radius j ->
  menne_bad_ball_witness mu (var_piece c j) (tilt_piece c j) n epsilon1 x rho <->
  ((epsilon1%:E * extended_positive_power (mu (Ball x rho)) (1 - n%:R^-1) <
      variation (Ball x rho))%E \/
    (epsilon1%:E * mu (Ball x rho) < tilt (Ball x rho))%E).
Proof.
move=> sub_D hx hrho.
have [dvar dtilt agree] := piece_facts sub_D.
have rho0 : 0 <= rho by case/andP: hrho=> /ltW.
have [ev et] := agree _ (piece_ball_sub hx hrho).
rewrite menne_bad_ball_witnessE ?ev ?et //.
- exact: menne_derivation_ball_finite mu_derivation rho0.
- by rewrite -ev; exact: menne_derivation_ball_finite dvar rho0.
- by rewrite -et; exact: menne_derivation_ball_finite dtilt rho0.
Qed.

(** Source for [menne_3_15_bad_set_borel]: Menne (2010), Lemma 3.15(2),
    p. 390: B is a Borel set. Direct formalisation, under the hypotheses
    listed in the header. *)
Theorem menne_3_15_bad_set_borel : borel_set B.
Proof.
have [Dset [countable_D dense_D]] := euclidean_metric_separable R (n + m).
pose I := [set i : X * nat | Dset i.1 /\ D i.1 i.2 `<=` U].
have countable_I : countable I.
  apply: sub_countable (subset_card_le (_ : I `<=` Dset `*` setT)) _.
    by move=> i [hi _]; split.
  exact: countableX countable_D (countableP _).
have e : B = \bigcup_(i in I) piece i.1 i.2.
  apply/seteqP; split=> x.
  - move=> [Cx [dens bad]].
    have [rho [/andP [rho0 rho2] alt]] : exists rho, 0 < rho < 2 * r /\
        ((epsilon1%:E * extended_positive_power (mu (Ball x rho)) (1 - n%:R^-1) <
          variation (Ball x rho))%E \/
        (epsilon1%:E * mu (Ball x rho) < tilt (Ball x rho))%E).
      case: bad=> [[rho [hr hb]]|[rho [hr hb]]]; exists rho; split=> //; [left | right]=> //.
    have [j hj] := radius_exhaustion rho2.
    have [off0 [rad0 gap]] := radius_bounds j.
    have [c [hc Dc]] : metric_open_ball x (offset j) `&` Dset !=set0.
      apply: dense_D; last exact: (@metric_open_ball_open R X x (offset j)).
      by exists x; rewrite /metric_open_ball /= mdistxx.
    have hcx : Ball c (offset j) x.
      by change (mdist c x <= offset j); rewrite metric_sym; exact: ltW.
    have sub_D : D c j `<=` U.
      move=> z hz; exists x=> //.
      have tri := metric_triangle x c z.
      change (is_true (mdist c z <= offset j + 2 * radius j)) in hz.
      change (is_true (mdist x c < offset j)) in hc.
      by change (mdist x z < 2 * r); lra.
    have hrho : 0 < rho < 2 * radius j by rewrite rho0 hj.
    exists (c, j)=> //=; split; first by split.
    split=> //; exists rho; split=> //.
    exact/(piece_witnessE sub_D hcx hrho).
  - move=> [[c j] [_ sub_D] [[Cx hcx] [dens [rho [hrho witness]]]]] /=.
    have [off0 [_ gap]] := radius_bounds j.
    have rho2 : 0 < rho < 2 * r.
      case/andP: hrho=> rho0 hr; rewrite rho0 /=; lra.
    split=> //; split=> //.
    have := (piece_witnessE sub_D hcx hrho).1 witness.
    by case=> hb; [left | right]; exists rho.
rewrite e; apply: borel_set_countable_union countable_I _=> -[c j] [_ sub_D] /=.
have [dvar dtilt _] := piece_facts sub_D.
have borel_piece : borel_set (C `&` Ball c (offset j)).
  apply: (borel_family_binary_intersection (borel_sets_family X)) menne_cylinder_borel _.
  exact: closed_borel_set (@metric_closed_ball_closed R X _ _).
exact: (@menne_bad_good_sets_borel R X mu (var_piece c j) (tilt_piece c j) n
  (C `&` Ball c (offset j)) (radius j) epsilon1 mu_derivation dvar dtilt n0 epsilon1_0
  borel_piece).1.
Qed.

(** Source for [menne_3_15_good_set_borel]: Menne (2010), Lemma 3.15(2),
    p. 390: A = C(T, a, r, h) ∖ B is a Borel set. Direct formalisation,
    under the hypotheses listed in the header. *)
Theorem menne_3_15_good_set_borel : borel_set (C `\` B).
Proof. exact: borel_set_difference menne_cylinder_borel menne_3_15_bad_set_borel. Qed.

End ApproximationBorel.
