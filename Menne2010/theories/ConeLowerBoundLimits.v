(** Menne (2010), proof of 3.2, pp. 379–380. Limit arguments for the
    contradiction proof of 3.2 when the planes T_i of the normalised
    sequence converge to a plane T instead of being rotated onto one fixed
    plane: the cone around a moving plane eventually contains every
    compact part of the limiting open cone, the limiting centre lies in
    the limiting plane, and a subsequence of the offsets, radii and
    centres converges. The weak convergence of varifolds in the open unit
    ball is tested only on K(G_n(B_1(0))); the part of a varifold over a
    compact C ⊆ U has the same integrals as the varifold for functions
    vanishing outside the part over C (Allard 4.2). These give the
    stationarity of the limit (Allard 4.11 in an open set) and the
    vanishing of the tilt of the limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets cardinality
  functions reals constructive_ereal ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerMetric InnerNorm InnerNormedTopology RealNormUP HilbertFormCompactness Hom HomInner
  HomNormBound
  EuclideanHomOperator HomSpaceTopology EuclideanAdditiveGroup MetricProductBackground
  MetricPairDistance TopologicalProductMaps
  MetricClosedBalls RealMetricBackground EuclideanClosedBallCompact FlatCompactnessFilters
  CompactMaximum NormMetricScaleContinuity MetricSubsetBackground MeasureUP MeasureBasic
  MeasurePushforward MeasureRestriction RadonMeasureUP RadonCompactRestriction
  PushforwardMeasurableSets MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP
  PartialZeroExtension RestrictedIntegralIdentity MeasureFamilySupremum MeasureFamilySupremumUP
  ExtendedRealBoundsUP CompactSupportFunctionUP IsotropyGroupTopology CompactSupportFunctionLattice
  CompactOpenContentUP RadonPositiveCompactOpenContent CountableOrderIntervals MeasureAlmostUP
  MeasureAlmostBasic MonotoneDaniellIntegralUP SummableRealFunctionUP ExtendedRealReciprocalBounds
  MeasureIntegralGraphEquivalence RadonBorelRegularity InnerProductUP Bilinear.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardExtendedLimits
  AllardImageVarifoldMaps AllardFirstVariation AllardFirstVariationFunctional
  AllardLocalVarifolds AllardLocalFirstVariation AllardLocalVarifoldSimilarity
  AllardRadialTranslation.
From Menne2010 Require Import MovingBallContainment.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [menne_increasing_cvg]: a strictly increasing sequence of
    natural numbers tends to infinity; used to pass to subsequences in the
    proof of Menne 3.2, p. 380. Supporting lemma. *)
Lemma menne_increasing_cvg (j : nat -> nat) :
  (forall i, (j i < j i.+1)%N) -> j @ \oo --> \oo.
Proof.
move=> increasing.
have lower i : (i <= j i)%N.
  elim: i=> [|i ih]; first exact: leq0n.
  exact: leq_ltn_trans ih (increasing i).
by move=> P [N _ PN]; exists N=> // i /= Ni; apply: PN; exact: leq_trans Ni (lower i).
Qed.

Section MovingPlanes.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation G := (projection_grassmann R n k).
Local Notation L T := (set_val T : Hom E E).

Lemma menne_hom_subE (f g : Hom E E) (x : E) : (f - g) x = f x - g x.
Proof. by apply/eqP; rewrite eq_sym subr_eq -hom_addE subrK. Qed.

(** Source for [menne_plane_norm_bound]: |T y| ≤ |S y| + |T − S| |y| for
    S, T ∈ G(n, k), Federer 1.7.9, p. 35. Supporting lemma. *)
Lemma menne_plane_norm_bound (S T : G) (y : E) :
  N (L T y) <= N (L S y) + mdist T S * N y.
Proof.
have decomposition : L T y = L S y + (L T - L S) y by rewrite menne_hom_subE addrC subrK.
rewrite decomposition.
apply: le_trans (real_seminorm_triangle (inner_norm_real_norm P).1 _ _) _.
rewrite lerD2l projection_grassmann_distanceE.
exact: hom_norm_vector_bound.
Qed.

Lemma menne_plane_continuous (T : G) : continuous (L T : X -> X).
Proof.
apply: (@metric_fixed_lipschitz_continuous R X X (L T) (euclidean_operator_norm (L T))
  (@hom_operator_norm_nonnegative R E E _ _ P P n _ (@coordinate_basisP R n) (L T)))=> x y.
rewrite !inner_metric_distanceE.
change (N (hom_as_linear (L T) x - hom_as_linear (L T) y) <=
  euclidean_operator_norm (L T) * N (x - y)).
rewrite -linearB.
exact: (@hom_operator_norm_bound R E E _ _ P P n _ (@coordinate_basisP R n) (L T) (x - y)).
Qed.

Lemma menne_plane_cone_continuous (T : G) (s : R) :
  continuous (fun y : X => (s * N y - N (L T y) : R^o)).
Proof.
have continuous_N : continuous (fun y : X => (N y : R^o)) := @norm_continuous R X.
have continuous_NL : continuous (fun y : X => (N (L T y) : R^o)).
  move=> y; exact: (@continuous_comp X X R^o (L T) (fun v : X => (N v : R^o)) y
    (@menne_plane_continuous T y) (continuous_N (L T y))).
have continuous_sN : continuous (fun y : X => (s * N y : R^o)).
  pose S := real_line_metric R.
  have continuous_scale : continuous (fun t : S => (s * t : S)).
    apply: (@metric_fixed_lipschitz_continuous R S S _ `|s| (normr_ge0 s))=> a b.
    by rewrite !real_line_metric_distanceE -mulrBr normrM.
  move=> y; exact: (@continuous_comp X S S (fun y : X => N y) (fun t : S => s * t)
    y (continuous_N y) (continuous_scale (N y))).
move=> y; exact: (@cvgB R [the pseudoMetricNormedZmodType R of R^o] X
    (nbhs y) (nbhs_filter y) _ _ _ _ (continuous_sN y) (continuous_NL y)).
Qed.

Lemma menne_plane_cone_open (T : G) (s : R) : open [set y : X | s * N y < N (L T y)].
Proof.
have preimage : [set y : X | s * N y < N (L T y)] =
    (fun y : X => (s * N y - N (L T y) : R^o)) @^-1` [set u : R^o | u < 0].
  by apply/seteqP; split=> y; rewrite /= subr_lt0.
rewrite preimage.
have open_ray : open [set u : R^o | u < 0] := @open_lt R 0.
exact: ((continuousP _).1 (@menne_plane_cone_continuous T s) _ open_ray).
Qed.

(** Source for [menne_moving_plane_cone_containment]: Menne (2010),
    p. 380: if T_j → T, a compact set K ⊆ B̄_1(0) inside the open cone
    {y : |T y| > s |y|} lies inside {y : |T_j y| > s |y|} for all large j.
    Supporting lemma. *)
Lemma menne_moving_plane_cone_containment (T_j : nat -> G) (T : G) (s : R) (K : set X) :
  T_j @ \oo --> T -> compact K -> (forall y, K y -> N y <= 1) ->
  K `<=` [set y | s * N y < N (L T y)] ->
  \forall j \near \oo, K `<=` [set y | s * N y < N (L (T_j j) y)].
Proof.
move=> converges compact_K bounded inside.
case: (pselect (K !=set0))=> nonempty_K; last first.
  have empty_K : K = set0.
    by apply/seteqP; split=> x // hx; apply: nonempty_K; exists x.
  by rewrite empty_K; near=> j.
pose phi (y : X) : R^o := s * N y - N (L T y).
have continuous_phi : continuous phi := @menne_plane_cone_continuous T s.
have [x [Kx maximal]] := continuous_compact_maximum nonempty_K compact_K continuous_phi.
have inside_x : s * N x < N (L T x) := inside x Kx.
pose m := N (L T x) - s * N x.
have positive_m : 0 < m by rewrite /m subr_gt0.
have near_T : \forall j \near \oo, ball T m (T_j j).
  exact: (cvg_ballP _ _).1 converges m positive_m.
near=> j.
have close : mdist T (T_j j) < m.
  have : ball T m (T_j j) by near: j.
  by rewrite ballEmdist.
move=> y Ky.
have bound := @menne_plane_norm_bound (T_j j) T y.
have small : mdist T (T_j j) * N y <= mdist T (T_j j).
  by rewrite ler_piMr ?mdist_ge0 ?bounded.
have phi_y : s * N y - N (L T y) <= s * N x - N (L T x) := maximal y Ky.
rewrite /m in close.
change (s * N y < N (L (T_j j) y)).
lra.
Unshelve. all: end_near.
Qed.

(** Source for [menne_limit_fixed_plane]: Menne (2010), p. 380: if
    T_j → T, z_j → z, |z_j| ≤ 1 and z_j ∈ T_j, then z ∈ T. Supporting
    lemma. *)
Lemma menne_limit_fixed_plane (T_j : nat -> G) (T : G) (z_j : nat -> X) (z : X) :
  T_j @ \oo --> T -> z_j @ \oo --> z -> (forall j, N (z_j j) <= 1) ->
  (forall j, L (T_j j) (z_j j) = z_j j) -> L T z = z.
Proof.
move=> converges_T converges_z bounded fixed.
pose H := hom_norm P P (@coordinate_basisP R n) (L T).
have H_nonnegative : 0 <= H := inner_norm_nonnegative _ _.
apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 P); apply/eqP.
apply/le_anti/andP; split; last exact: inner_norm_nonnegative.
rewrite leNgt; apply/negP=> positive.
pose e := N (L T z - z) / 2 / (H + 2).
have positive_H2 : 0 < H + 2 by lra.
have positive_e : 0 < e.
  by rewrite /e; apply: divr_gt0=> //; apply: divr_gt0=> //; lra.
have near_T : \forall j \near \oo, ball T e (T_j j).
  exact: (cvg_ballP _ _).1 converges_T e positive_e.
have near_z : \forall j \near \oo, ball z e (z_j j).
  exact: (cvg_ballP _ _).1 converges_z e positive_e.
have [j [Tj zj]] := filter_ex (filterI near_T near_z).
move: Tj zj; rewrite !ballEmdist=> Tj_set zj_set.
have Tj : mdist T (T_j j) < e := Tj_set.
have zj : mdist z (z_j j) < e := zj_set.
have decomposition : L T z - z =
    L T (z - z_j j) + (L T - L (T_j j)) (z_j j) + (z_j j - z).
  rewrite menne_hom_subE fixed.
  have linear_part : L T (z - z_j j) = L T z - L T (z_j j).
    change (hom_as_linear (L T) (z - z_j j) =
      hom_as_linear (L T) z - hom_as_linear (L T) (z_j j)).
    by rewrite linearB.
  rewrite linear_part.
  have e1 : L T z - z = (L T z - L T (z_j j)) + (L T (z_j j) - z) by rewrite addrA subrK.
  have e2 : L T (z_j j) - z = (L T (z_j j) - z_j j) + (z_j j - z) by rewrite addrA subrK.
  by rewrite e1 e2 addrA.
have triangle := real_seminorm_triangle (inner_norm_real_norm P).1.
have first : N (L T (z - z_j j)) <= H * mdist z (z_j j).
  rewrite inner_metric_distanceE; exact: hom_norm_vector_bound.
have second : N ((L T - L (T_j j)) (z_j j)) <= mdist T (T_j j).
  have := hom_norm_vector_bound P P (@coordinate_basisP R n) (L T - L (T_j j)) (z_j j).
  rewrite -projection_grassmann_distanceE=> vector_bound.
  apply: le_trans vector_bound _.
  by rewrite ler_piMr ?mdist_ge0 ?bounded.
have third : N (z_j j - z) = mdist z (z_j j).
  by rewrite inner_metric_distanceE -inner_normN opprB.
have sum : N (L T z - z) <=
    N (L T (z - z_j j)) + N ((L T - L (T_j j)) (z_j j)) + N (z_j j - z).
  rewrite decomposition.
  apply: le_trans (triangle _ _) _.
  by rewrite lerD2r; exact: triangle.
have Hz : H * mdist z (z_j j) <= H * e by apply: ler_wpM2l=> //; exact: ltW.
have half : H * e + 2 * e = N (L T z - z) / 2.
  by rewrite -mulrDl /e mulrC divfK // gt_eqF.
clearbody e H.
have total : N (L T z - z) <= H * e + 2 * e by lra.
lra.
Qed.

(** Source for [menne_moving_cone_containment]: Menne (2010), p. 380: if
    T_j → T, z_j → z and t_j → t, a compact set K ⊆ B̄_1(0) inside
    {y : |y − z| < t, |T y| > s |y|} lies inside
    {y : |y − z_j| < t_j, |T_j y| > s |y|} for all large j. Supporting
    lemma. *)
Lemma menne_moving_cone_containment (T_j : nat -> G) (T : G) (z_j : nat -> X) (z : X)
    (t_j : nat -> R) (t s : R) (K : set X) :
  T_j @ \oo --> T -> z_j @ \oo --> z -> (fun j => (t_j j : R^o)) @ \oo --> t ->
  compact K -> (forall y, K y -> N y <= 1) ->
  K `<=` [set y | mdist z y < t /\ s * N y < N (L T y)] ->
  \forall j \near \oo, K `<=` [set y | mdist (z_j j) y < t_j j /\ s * N y < N (L (T_j j) y)].
Proof.
move=> converges_T converges_z converges_t compact_K bounded inside.
have ball := @menne_moving_ball_compact_containment R X z_j z t_j t setT K converges_z
  converges_t compact_K (fun y Ky => conj (inside y Ky).1 I).
have plane := @menne_moving_plane_cone_containment T_j T s K converges_T compact_K bounded
  (fun y Ky => (inside y Ky).2).
near=> j.
have ball_j : K `<=` [set x | mdist (z_j j) x < t_j j] `&` setT by near: j.
have plane_j : K `<=` [set y | s * N y < N (L (T_j j) y)] by near: j.
move=> y Ky; split; last exact: plane_j y Ky.
by have [] := ball_j y Ky.
Unshelve. all: end_near.
Qed.

End MovingPlanes.

(** The set where one continuous real function is below another is closed. *)
Local Lemma closed_le_continuous (R : realType) (T : topologicalType) (f g : T -> R^o) :
  continuous f -> continuous g -> closed [set p | f p <= g p].
Proof.
move=> hf hg.
have -> : [set p | f p <= g p] = (fun p => g p - f p) @^-1` [set x : R^o | 0 <= x].
  by apply/seteqP; split=> p /=; rewrite subr_ge0.
apply: preimage_closed; last exact: closed_ge.
by move=> p _; exact: (@continuousB R R^o T g f p (hg p) (hf p)).
Qed.

Section MovingParameterCompactness.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation S := (real_line_metric R).
Variables (M : R) (d t : nat -> R) (z : nat -> X).
Local Notation cb b := (@metric_closed_ball R X 0 b).
Local Notation Q := (@metric_product R (@metric_product R S S) X).

(** Source for [menne_moving_parameter_compactness]: Menne (2010), p. 380:
    a subsequence of the normalised offsets, radii and centres converges,
    with the bounds of 3.2 and a positive limiting radius; the same as
    [menne_moving_cone_parameter_compactness] without the plane condition,
    which is passed to the limit by [menne_limit_fixed_plane]. Proof step. *)
Theorem menne_moving_parameter_compactness :
  (forall i, [ /\ 0 <= d i, 0 < t i, Num.max (d i) 1 <= M*t i, d i+t i <= 1 &
      cb (d i) (z i) ]) ->
  exists (j : nat -> nat) (d0 t0 : R) (z0 : X),
    [ /\ (forall i, (j i < j i.+1)%N),
      (fun i => (d (j i) : R^o)) @ \oo --> d0,
      (fun i => (t (j i) : R^o)) @ \oo --> t0,
      (fun i => z (j i)) @ \oo --> z0 &
      [ /\ 0 <= d0, 0 < t0, Num.max d0 1 <= M*t0, d0+t0 <= 1 & cb d0 z0 ] ].
Proof.
move=> bounds.
pose u i : Q := ((d i,t i),z i).
pose du (w : Q) : R^o := w.1.1.
pose tu (w : Q) : R^o := w.1.2.
pose zu (w : Q) : X := w.2.
pose K : set Q := (`[0,1] `*` `[0,1]) `*` cb 1.
pose D1 : set Q := [set w | 1 <= M*tu w].
pose D2 : set Q := [set w | du w <= M*tu w].
pose D3 : set Q := [set w | du w+tu w <= 1].
pose D4 : set Q := [set w | cb (du w) (zu w)].
pose D := D1 `&` (D2 `&` (D3 `&` (D4 `&` K))).
have cd : continuous du.
  move=> w; exact: continuous_comp (@first_projection_continuous _ _ w)
    (@first_projection_continuous _ _ w.1).
have ct : continuous tu.
  move=> w; exact: continuous_comp (@first_projection_continuous _ _ w)
    (@second_projection_continuous _ _ w.1).
have cz : continuous zu := @second_projection_continuous _ _.
have cMt : continuous (fun w : Q => (M*tu w : R^o)).
  by move=> w; apply: cvgM; [exact: cvg_cst | exact: ct].
have csum : continuous (fun w : Q => (du w+tu w : R^o)).
  by move=> w; apply: cvgD; [exact: cd | exact: ct].
have cdist : continuous (fun w : Q => (mdist (0 : X) (zu w) : R^o)).
  pose pair (w : Q) : (X * X)%type := (0,zu w).
  have pair_continuous : continuous pair :=
    topological_pair_continuous (@cst_continuous Q X (0 : X)) cz.
  move=> w.
  exact: (@continuous_comp Q [the topologicalType of (X * X)%type] S
    pair (fun p => mdist p.1 p.2) w (@pair_continuous w)
    (@metric_pair_distance_continuous R X (pair w))).
have closed1 : closed D1 := closed_le_continuous (@cst_continuous Q R^o 1) cMt.
have closed2 : closed D2 := closed_le_continuous cd cMt.
have closed3 : closed D3 := closed_le_continuous csum (@cst_continuous Q R^o 1).
have closed4 : closed D4 := closed_le_continuous cdist cd.
have compact_segment : @compact S `[0,1] := @segment_compact R 0 1.
have compact_K : compact K := compact_setX (compact_setX compact_segment compact_segment)
  (@euclidean_closed_metric_ball_compact R n 0 1).
have closed_K := compact_closed (@metric_hausdorff R Q) compact_K.
have compact_D : compact D.
  apply: (@subclosed_compact Q D K); [|exact compact_K | by move=> w [_ [_ [_ [_ hw]]]]].
  exact: closedI closed1 (closedI closed2 (closedI closed3 (closedI closed4 closed_K))).
have in_D i : D (u i).
  have [di ti compare sum dist] := bounds i.
  have /andP [scaled_d scaled_one] : (d i <= M*t i) && (1 <= M*t i) by rewrite -ge_max.
  have d1 : d i <= 1 by lra.
  have t1 : t i <= 1 by lra.
  split; first exact scaled_one.
  split; first exact scaled_d.
  split; first exact sum.
  split; first exact dist.
  split.
  - by split; rewrite /mkset in_itv /= ?di ?d1 ?(ltW ti) ?t1.
  - exact: le_trans dist d1.
have [j [w [step in_dw converges]]] := @metric_compact_sequence_member R Q D u compact_D in_D.
have [scaled_one [scaled_d [sum [dist [[hd ht] _]]]]] := in_dw.
have /andP [d0 d1] : 0 <= du w <= 1 by move: hd; rewrite /mkset in_itv.
have /andP [t0 t1] : 0 <= tu w <= 1 by move: ht; rewrite /mkset in_itv.
have positive_t : 0 < tu w.
  case: (ltP 0 (tu w))=> // nonpositive.
  have zero : tu w = 0 by apply/le_anti/andP; split.
  change (is_true (1 <= M*tu w)) in scaled_one.
  by move: scaled_one; rewrite zero mulr0 ler10.
exists j, (du w), (tu w), (zu w); split; first exact step.
- exact: (@continuous_cvg nat Q R^o \oo _ (fun i => u (j i)) du w (cd w) converges).
- exact: (@continuous_cvg nat Q R^o \oo _ (fun i => u (j i)) tu w (ct w) converges).
- exact: (@continuous_cvg nat Q X \oo _ (fun i => u (j i)) zu w (cz w) converges).
- split; [exact d0 | exact positive_t | | exact sum | exact dist].
  by rewrite ge_max; apply/andP; split.
Qed.

End MovingParameterCompactness.

Section LocalLimits.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation G := (projection_grassmann R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation KL := (@compactly_supported_continuous_functions R L).
Local Notation KB := (@compactly_supported_continuous_functions R GB).
Local Notation cut V C := (@allard_local_base_cut R n k U V C).
Local Notation variation V := (@allard_local_total_first_variation R n k U V).
Local Notation dvi := (@simplified_first_variation_integrand R n k).

Lemma menne_local_compact_preimage (C : set X) :
  compact C -> C `<=` U -> compact (inc @^-1` (pi @^-1` C)).
Proof.
move=> compact_C C_U.
exact: (@set_type_compact_preimage GB (pi @^-1` U) (pi @^-1` C)
  (@grassmann_bundle_point_proper R n k C compact_C) (fun z hz => C_U _ hz)).
Qed.

(** Source for [menne_local_cut_radon_value]: Allard 4.2, p. 434: the part
    of a varifold V in U over a compact C ⊆ U has the integral of V for
    every φ ∈ K(G_k(R^n)) vanishing outside {(x, S) : x ∈ C}. Supporting
    lemma. *)
Lemma menne_local_cut_radon_value (V : set L -> \bar R) (C : set X) (phi : GB -> R) :
  @allard_local_varifold R n k U V -> compact C -> C `<=` U -> KB phi ->
  (forall z, ~ C z.1 -> phi z = 0) ->
  radon_value (cut V C) phi = radon_value V (phi \o inc).
Proof.
move=> is_V compact_C C_U compact_phi off_C.
have [measure_V radon_V] := is_V.
have is_cut := allard_local_base_cut_varifold is_V compact_C C_U.
pose B := pi @^-1` C.
pose M := @allard_local_to_ambient R n k U V.
have cut_restriction : cut V C = measure_restrict M B by [].
have measurable_B : measure_measurable M B.
  apply: pushforward_measurable_from_preimage.
  exact: (@radon_compact_measurable R L V measure_V radon_V _
    (menne_local_compact_preimage compact_C C_U)).
have measure_M : is_measure M := measure_pushforward_is_measure inc measure_V.
have integral := radon_value_integral (varifold_measure is_cut) (varifold_radon is_cut)
  compact_phi.
rewrite cut_restriction in integral.
have extended := (@restricted_integral_zero_extension_iff R GB M measure_M B
  (real_total_integrand phi) _ measurable_B).1 integral.
have whole : is_measure_integral M (real_total_integrand phi)
    (radon_value (cut V C) phi)%:E.
  apply: measure_integral_graph_equivalent extended=> z y.
  rewrite partial_function_zero_extension_graph !real_total_integrand_graph.
  split.
  - case=> [[_ ->] //|[outside ->]].
    by rewrite off_C.
  - move=> <-; case: (pselect (B z))=> inside; [left|right]; split=> //.
    by rewrite off_C.
have injective_inc : injective inc.
  by move=> w w'; exact: allard_metric_subset_eq.
have pulled := (@allard_injective_pushforward_integral R L GB V inc phi _ measure_V
  injective_inc).1 whole.
by rewrite (radon_valueP pulled).
Qed.

Lemma menne_local_test_integrand (C : set X) (g : X -> X) (Dg : X -> Hom X X) :
  compact C -> C `<=` U -> first_variation_admissible (interior C) g Dg ->
  [/\ KB (dvi Dg), forall z, ~ C z.1 -> dvi Dg z = 0 & KL (dvi Dg \o inc)].
Proof.
move=> compact_C C_U [test_g spt_g _].
have K_dvi := @first_variation_integrand_K R n k g Dg test_g.
have off_C (z : GB) : ~ C z.1 -> dvi Dg z = 0.
  move=> outside; rewrite /simplified_first_variation_integrand.
  rewrite (@test_field_differential_support R n g Dg test_g); last first.
    by move=> in_spt; apply: outside; exact: interior_subset (spt_g _ in_spt).
  exact: (bil0l (inner_bilinear (hom_inner_productP _ _ _))).
split=> //; split.
- move=> w; apply: continuous_comp; last exact: K_dvi.1.
  exact: (@metric_subset_inclusion_continuous R GB (pi @^-1` U) w).
- have compact_pre := menne_local_compact_preimage compact_C C_U.
  apply: (real_function_compact_support_in_closed_set compact_pre).
    exact: compact_closed (@metric_hausdorff R L) compact_pre.
  by move=> w outside; exact: off_C.
Qed.

(** Source for [menne_local_limit_stationary]: Allard 4.11, p. 442, for
    varifolds in an open set U, as used in Menne (2010), p. 380: if
    V_j → V weakly on K(G_k(U)) and ‖δV_j‖(U) ≤ b_j → 0, then V is
    stationary in U. Supporting lemma. *)
Theorem menne_local_limit_stationary (V_ : nat -> set L -> \bar R) (V : set L -> \bar R)
    (b : nat -> R) :
  (forall j, @allard_local_varifold R n k U (V_ j)) -> @allard_local_varifold R n k U V ->
  (forall f, KL f -> (fun j => radon_value (V_ j) f) @ \oo --> radon_value V f) ->
  b @ \oo --> 0 -> (forall j, (variation (V_ j) U <= (b j)%:E)%E) ->
  variation V U = 0%E.
Proof.
move=> is_V_ is_V converges b_zero bounds.
apply/eqP; rewrite eq_le (measure_nonnegative (allard_local_total_first_variation_is_measure is_V)).
rewrite andbT.
apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ _)).
move=> _ [C [[compact_C C_U] ->]].
rewrite /measure_restrict.
have open_C : open (interior C) := open_interior C.
apply: le_trans (total_first_variation_mono _ (fun x (hx : (interior C `&` U) x) => hx.1)) _.
rewrite (total_first_variation_open _ open_C).
apply: ge_ereal_sup=> _ [g [Dg [admissible ->]]].
have [test_g spt_g norm_g] := admissible.
have [K_dvi off_C K_psi] := menne_local_test_integrand compact_C C_U admissible.
rewrite lee_fin /first_variation (menne_local_cut_radon_value is_V compact_C C_U K_dvi off_C).
have upper j : radon_value (V_ j) (dvi Dg \o inc) <= b j.
  have is_cut_j := allard_local_base_cut_varifold (is_V_ j) compact_C C_U.
  rewrite -(menne_local_cut_radon_value (is_V_ j) compact_C C_U K_dvi off_C).
  have bound := first_variation_bound is_cut_j test_g spt_g ltr01 norm_g.
  rewrite mul1e -(total_first_variation_open _ open_C) in bound.
  rewrite -(allard_local_total_first_variationE (is_V_ j) compact_C C_U (@subset_refl _ _))
    in bound.
  have interior_U : interior C `<=` U by move=> x hx; exact: C_U (interior_subset hx).
  have mono := measure_mono (allard_local_total_first_variation_is_measure (is_V_ j))
    interior_U.
  have total := le_trans bound (le_trans mono (bounds j)).
  rewrite lee_fin in total.
  exact: le_trans (ler_norm _) total.
apply: (ler_cvg_to (converges _ K_psi) b_zero).
by apply: filterE=> j; exact: upper.
Qed.

(** Source for [menne_local_flat_planes]: Menne (2010), p. 380: if
    V_j → V weakly on K(G_k(U)) and ∫ f(x, S) |S − T| dV_j(x, S) ≤ b_j → 0
    for all f ∈ K(G_k(U)) with 0 ≤ f ≤ 1, then V-almost every (x, S)
    satisfies S = T. The proof is that of [menne_weak_limit_flat_planes]
    on the locally compact space G_k(U). Supporting lemma. *)
Theorem menne_local_flat_planes (V : set L -> \bar R) (T : G) (b : nat -> R)
    (V_ : nat -> set L -> \bar R) :
  open U -> @allard_local_varifold R n k U V ->
  (forall f, KL f -> (fun j => radon_value (V_ j) f) @ \oo --> radon_value V f) ->
  b @ \oo --> 0 ->
  (forall j f, is_compact_open_test_function setT f ->
    radon_value (V_ j) (fun w => f w * mdist T (inc w).2) <= b j) ->
  V [set w | (inc w).2 <> T] = 0%E.
Proof.
move=> open_U [measure_V radon_V] converges b_zero tilt_bound.
pose tilt (w : L) : R := mdist T (inc w).2.
have locally_compact_L := @allard_local_bundle_locally_compact R n k U open_U.
have continuous_tilt : continuous (fun w : L => (tilt w : real_line_metric R)).
  have continuous_distance : continuous (fun S : G => (mdist T S : real_line_metric R)).
    apply: (@metric_fixed_lipschitz_continuous R _ (real_line_metric R) _ 1 ler01)=> S S'.
    rewrite real_line_metric_distanceE mul1r.
    by have h := metric_pair_distance_change_bound T S T S'; rewrite mdistxx add0r in h.
  move=> w.
  have plane_w := continuous_comp
    (@metric_subset_inclusion_continuous R GB (pi @^-1` U) w)
    (@grassmann_bundle_plane_continuous R n k (inc w)).
  exact: continuous_comp plane_w (continuous_distance (inc w).2).
have product_compact f : KL f -> KL (fun w => f w * tilt w).
  move=> compact_f; split.
  - move=> w; exact: (@continuousM R L f tilt w (compact_f.1 w) (continuous_tilt w)).
  - apply: (@compact_support_unary_operation R L f (fun w => f w * tilt w) compact_f.2).
    by move=> w ->; rewrite mul0r.
have test_off (B : set L) (f : L -> R) :
    is_compact_open_test_function B f -> forall w, ~ B w -> f w = 0.
  move=> test_f w outside; apply: real_function_zero_off_support=> h.
  exact: outside (test_f.2.2 w h).
have vanishing f : is_compact_open_test_function setT f ->
    radon_value V (fun w => f w * tilt w) = 0.
  move=> test_f.
  pose g w := f w * tilt w.
  have compact_g := product_compact f test_f.1.
  have nonnegative w : 0 <= g w := mulr_ge0 (andP (test_f.2.1 w)).1 (mdist_ge0 _ _).
  have value_nonnegative := radon_value_nonnegative measure_V radon_V compact_g nonnegative.
  have v0 : radon_value V g <= 0.
    apply: (ler_cvg_to (converges g compact_g) b_zero).
    by apply: filterE=> j; exact: tilt_bound.
  by apply/le_anti/andP; split.
have level_null e : 0 < e -> V [set w | e < tilt w] = 0%E.
  move=> e_pos.
  pose B := [set w : L | e < tilt w].
  have open_B : open B := (continuousP _).1 continuous_tilt _
    (order_strict_upper_ray_open (e : real_line_metric R)).
  have content := @radon_positive_compact_open_content R L V measure_V radon_V
    (radon_value V) locally_compact_L
    (fun f hf => radon_value_integral measure_V radon_V hf.1) B open_B.
  apply/eqP; rewrite eq_le (measure_nonnegative measure_V) andbT.
  apply: (extended_real_supremum_least content)=> _ [f [test_f ->]].
  have test_T : is_compact_open_test_function setT f.
    split; first exact: test_f.1.
    by split; [exact: test_f.2.1 | by []].
  have zero := vanishing f test_T.
  have Daniell := radon_value_daniell measure_V radon_V.
  have comparison := @monotone_daniell_integral_monotone R L KL (radon_value V) Daniell
    (fun w => e * f w) (fun w => f w * tilt w) (compactly_supported_real_scale e test_f.1)
    (product_compact f test_f.1).
  have pointwise w : e * f w <= f w * tilt w.
    case: (pselect (B w))=> hw; last by rewrite (@test_off B f test_f w hw) mulr0 mul0r.
    rewrite (mulrC e (f w)).
    exact: (ler_wpM2l (andP (test_f.2.1 w)).1 (ltW hw)).
  have estimate := comparison pointwise.
  rewrite (radon_value_scale e measure_V radon_V test_f.1) zero in estimate.
  have scaled_zero : e * radon_value V f <= e * 0 by rewrite mulr0.
  by rewrite lee_fin; move: scaled_zero; rewrite (ler_pM2l e_pos).
pose bad j := [set w : L | (j.+1%:R)^-1 < tilt w].
have null_bad j : V (bad j) = 0%E by apply: level_null; rewrite invr_gt0 ltr0n.
have null_union := @measure_null_countable_union R L nat V measure_V setT bad
  (countableP _) (fun j _ => null_bad j).
apply: (measure_null_subset measure_V _ null_union).
move=> w unequal.
have positive_tilt : 0 < tilt w.
  by rewrite mdist_gt0; apply/eqP=> equal; apply: unequal; symmetry.
have [j hj] := positive_reciprocal_nat_small positive_tilt.
by exists j.
Qed.

End LocalLimits.
