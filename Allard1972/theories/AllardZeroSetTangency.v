(** Allard (1972), 4.6(1), printed p. 438, for M = U = R^n; blueprint
    al:4.6(1). If f ∈ D(R^n, R), V ∈ V_k(R^n), spt ‖V‖ ⊆ {x : f(x) = 0}
    and ‖δV‖ is a Radon measure, then im S ⊆ ker Df(x) for V almost all
    (x, S) ([allard_4_6_1]).

    The proof follows the blueprint. The gradient is taken in the
    standard coordinates, grad f(x) = Σ_i Df(x)(e_i) e_i, so that
    Df(x)(w) = grad f(x) • w ([coordinate_gradientE]); it is a test field
    ([coordinate_gradient_test_field]), and so is g = f grad f. By 2.3(4),
    Dg(x) • S = f(x) D(grad f)(x) • S + Df(x)(S(grad f(x))), and the last
    term is |S(grad f(x))|^2. Since ‖δV‖(R^n ~ spt ‖V‖) = 0
    ([total_first_variation_support_null]) and g vanishes on spt ‖V‖,
    4.3(2) gives δV(g) = 0 ([first_variation_vanishing_on_support]). The
    integrand of δV(g) equals |S(grad f(x))|^2 for V almost all (x, S),
    because ‖V‖(R^n ~ spt ‖V‖) = 0. A nonnegative integrand with zero
    integral vanishes almost everywhere; this is shown with the positive
    part of the continuous integrand, which belongs to K(G_k(R^n)), and the
    estimate ε V{p > ε} ≤ V(p) of Federer 2.4.2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets cardinality
  functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness Hom HomInner
  Bilinear InnerProductUP NormDifferentialUP NormRegularity
  NormRegularityOperations NormRegularityBilinear NormDifferentialScalarProduct
  NormDifferentialLinear NormOpenDomainLaws RealNormUP MeasureUP MeasureSupport
  RadonSupport RadonMeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralAlmostEquality MeasureConullZeroIntegral MeasureAlmostUP
  MeasureAlmostBasic SummableRealFunctionUP PartialFunctionUP
  EssentialKernelDirectionalDerivative EuclideanStiefelInnerSplitting
  InnerFiniteSynthesis OrthonormalFamilies LinearBasis NormClassOneUP
  CompactSupportFunctionUP CompactSupportFunctionLattice FunctionLatticeUP
  RealMetricBackground NormClassOneDirectionalField SmoothCompactSet
  NormMetric EuclideanClosedSupportTubeNorm.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors
  AllardHomInnerProduct AllardVarifolds AllardWeakTopology AllardFirstVariation
  AllardFirstVariationFunctional AllardFirstVariationRepresentation
  AllardFirstVariationDerivative AllardFirstVariationScalarProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ZeroSetTangency.
Variable R : realType.
Variables n k : nat.
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation hb := (@coordinate_basisP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation RM := (real_norm_metric_space hN).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation e := (@coordinate_basis R n).
Local Notation GB := (grassmann_bundle R n k).
Local Notation KB := (@compactly_supported_continuous_functions R GB).
Local Notation dvi := (@simplified_first_variation_integrand R n k).
Local Notation spt_weight V := (measure_support (varifold_weight V)).

(** Source for [coordinate_gradient]: Federer 3.1.1, p. 209, and Allard
    4.6(1), p. 438: grad f(x) = Σ_i Df(x)(e_i) e_i for the standard
    orthonormal basis e_1, ..., e_n of R^n. Definition. *)
Definition coordinate_gradient (Df : E -> Hom E R^o) (x : E) : E :=
  \sum_i Df x (e i) *: e i.

(** Source for [dot_suml]: Federer 1.7.1, p. 28: the inner product is
    additive in its first argument. Supporting lemma. *)
Local Lemma dot_suml (I : Type) (r : seq I) (F : I -> E) (y : E) :
  dot (\sum_(i <- r) F i) y = \sum_(i <- r) dot (F i) y.
Proof.
elim: r=> [|i r ih]; first by rewrite !big_nil (bil0l (inner_bilinear P)).
by rewrite !big_cons (bilDl (inner_bilinear P)) ih.
Qed.

(** Source for [dot_sumr]: Federer 1.7.1, p. 28: the inner product is
    additive in its second argument. Supporting lemma. *)
Local Lemma dot_sumr (I : Type) (r : seq I) (F : I -> E) (y : E) :
  dot y (\sum_(i <- r) F i) = \sum_(i <- r) dot y (F i).
Proof.
elim: r=> [|i r ih]; first by rewrite !big_nil (bil0r (inner_bilinear P)).
by rewrite !big_cons (bilDr (inner_bilinear P)) ih.
Qed.

(** Source for [coordinate_gradientE]: Federer 3.1.1, p. 209: the gradient
    is characterised by Df(x)(w) = grad f(x) • w. Supporting lemma. *)
Lemma coordinate_gradientE (Df : E -> Hom E R^o) x (w : E) :
  Df x w = dot (coordinate_gradient Df x) w.
Proof.
have hw := inner_finite_synthesis_coordinates (hB := P) hb
  (@euclidean_coordinate_orthonormal_family R n) w.
have hw' : w = \sum_i dot w (e i) *: e i :> E.
  rewrite -[in LHS]hw /inner_finite_synthesis; apply: eq_bigr=> i _.
  by congr (_ *: _); exact: (inner_coordinateE P (e i) w).
have ho := @euclidean_coordinate_orthonormal_family R n.
have hc i : dot (coordinate_gradient Df x) (e i) = Df x (e i).
  rewrite /coordinate_gradient dot_suml (bigD1 i) // big1.
  - rewrite (bilZl (inner_bilinear P)) ho eqxx /=.
    by rewrite addr0; exact: mulr1.
  - move=> j hji; rewrite (bilZl (inner_bilinear P)) ho.
    by rewrite (negbTE hji); exact: mulr0.
rewrite [in LHS]hw' [in RHS]hw' linear_sum dot_sumr; apply: eq_bigr=> i _.
rewrite linearZ (bilZr (inner_bilinear P)) hc.
by [].
Qed.

(** Source for [coordinate_gradient_component_class]: Federer 3.1.11,
    p. 221: the partial derivative [x ↦ Df(x)(e_i)] of a map of class
    infinity is of class infinity. Supporting lemma. *)
Lemma coordinate_gradient_component_class (f : E -> R^o)
    (Df : E -> Hom E R^o) i :
  norm_class_all_orders hN hAbs setT f ->
  (forall x, has_norm_differential N abs setT f x (Df x)) ->
  norm_class_all_orders hN hAbs setT (fun x => Df x (e i)).
Proof.
move=> hf hD j.
exact: (actual_directional_derivative_class (e i) (hf j.+1) (fun x _ => hD x)).
Qed.

(** Source for [differential_zero_off_support]: Federer 4.1.1, p. 346:
    the differential of f vanishes off spt f. Supporting lemma. *)
Lemma differential_zero_off_support (f : E -> R^o) (Df : E -> Hom E R^o) :
  (forall x, has_norm_differential N abs setT f x (Df x)) ->
  compact (closure [set x : X | f x != 0]) ->
  forall x, ~ closure [set x : X | f x != 0] x -> Df x = 0.
Proof.
move=> hD hc x hx.
pose C : set E := closure [set x : X | f x != 0].
have hCr : compact (C : set RM) := (inner_norm_compact_topology_iff P C).1 hc.
pose K := @Build_smooth_compact_set R E N hN (fun _ => True) C (fun _ _ => I) hCr.
have hzero y : ~ smooth_compact_carrier K y -> f y = 0.
  move=> hy; apply/eqP/negPn/negP=> hn; apply: hy.
  exact: (@subset_closure X _ y hn).
exact: (@norm_differential_zero_off_compact R E R^o N abs hN hAbs K f Df hzero
  (fun y => hD y) x hx).
Qed.

(** Source for [coordinate_gradient_test_field]: Allard 4.6(1), p. 438:
    for f ∈ D(R^n, R), grad f is a smooth vector field with compact
    support. Supporting lemma. *)
Lemma coordinate_gradient_test_field (f : E -> R^o) (Df : E -> Hom E R^o) :
  norm_class_all_orders hN hAbs setT f ->
  (forall x, has_norm_differential N abs setT f x (Df x)) ->
  compact (closure [set x : X | f x != 0]) ->
  exists Dh, is_first_variation_test_field setT (coordinate_gradient Df) Dh.
Proof.
move=> hf hD hc.
have hint (x : E) : norm_domain_interior N setT x := norm_full_domain_interior N x.
have term i : exists Dt, is_first_variation_test_field setT
    (fun x => Df x (e i) *: e i) Dt.
  have hci := coordinate_gradient_component_class i hf hD.
  have [Dc hDc] := (norm_class_firstP hN hAbs setT (fun x => Df x (e i))).1 (hci 1%N).
  exists (fun x => scalar_vector_product_linear_term (Df x (e i)) (e i) (Dc x) 0).
  apply: (test_field_intro (K := closure [set x : X | f x != 0])).
  - move=> j; apply: norm_class_scalar_product; first exact: hci j.
    exact: (norm_class_constant hN hN (e i) j (fun x _ => hint x)).
  - move=> x; apply: (norm_differential_scalar_product hN hN).
    + exact: (norm_class_one_differential hDc I).
    + exact: (norm_differential_constant hN hN (e i) (hint x)).
  - exact: hc.
  - move=> x hx; rewrite (differential_zero_off_support hD hc hx).
    by rewrite hom_zeroE scale0r.
have [Dt hDt] := choice term.
exists (fun x => \sum_i Dt i x).
exact: (test_field_sum (index_enum 'I_n) hDt).
Qed.

(** Source for [total_first_variation_support_null]: blueprint
    al:4.6(1), proof: spt ‖δV‖ ⊆ spt ‖V‖, since δV(g) = 0 whenever
    spt g ∩ spt ‖V‖ = ∅; that is, ‖δV‖(R^n ~ spt ‖V‖) = 0. Proof step. *)
Lemma total_first_variation_support_null (V : set GB -> \bar R) :
  is_varifold V -> total_first_variation V (~` spt_weight V) = 0%E.
Proof.
move=> hV; have [hm hr] := allard_3_1 hV.
apply: (first_variation_weight_null_open hV).
- exact: closed_openC (@measure_support_closed R X (varifold_weight V)).
- exact: radon_support_complement_null hm hr.
Qed.

(** Source for [first_variation_vanishing_on_support]: blueprint
    al:4.6(1), proof: if g ∈ X(R^n) vanishes on spt ‖V‖ and ‖δV‖ is a
    Radon measure, then δV(g) = ∫ g • η(V; ·) d‖δV‖ = 0 by 4.3(2). Proof
    step. *)
Lemma first_variation_vanishing_on_support (V : set GB -> \bar R)
    (g : E -> E) (Dg : E -> Hom E E) :
  is_varifold V -> is_radon_measure (total_first_variation V) ->
  is_first_variation_test_field setT g Dg ->
  (forall x, spt_weight V x -> g x = 0) -> first_variation V Dg = 0.
Proof.
move=> hV hr hg hzero.
have [eta [_ _ _ hrep]] := allard_4_3_2 hV hr.
have hm := total_first_variation_is_measure hV.
have h0 : is_measure_integral (total_first_variation V)
    (real_total_integrand (fun x : X => dot (g x) (eta x))) 0%E.
  apply: (measure_almost_zero_integral hm).
  apply: (measure_almost_everywhere_mono hm _ (total_first_variation_support_null hV)).
  move=> x hx; apply/real_total_integrand_graph.
  by rewrite (hzero x hx) (bil0l (inner_bilinear P)).
have := measure_integral_unique (hrep g Dg hg) h0.
by move=> [].
Qed.

(** Source for [positive_part_K]: Federer 2.5.13, p. 106: K(X) is a
    function lattice, hence closed under [f ↦ f - min(f, 0)].
    Supporting lemma. *)
Lemma positive_part_K (q : GB -> R) :
  KB q -> KB (fun z => q z - Num.min (q z) 0).
Proof.
move=> hq; have hL := @compactly_supported_continuous_functions_lattice R GB.
apply: (function_lattice_ordered_difference hL); first last.
- by move=> z; rewrite ge_min lexx.
- exact: hq.
- exact: (function_lattice_minimum hL hq (@compactly_supported_zero_function R GB)).
Qed.

(** Source for [nonnegative_K_value_zero]: Federer 2.4.2 and 2.5.13: if
    p ∈ K(G_k(R^n)) is nonnegative and V(p) = 0, then p = 0 for V almost
    all points, by ε V{p > ε} ≤ V(p). Supporting lemma. *)
Lemma nonnegative_K_value_zero (V : set GB -> \bar R) (p : GB -> R) :
  is_varifold V -> KB p -> (forall z, 0 <= p z) -> radon_value V p = 0 ->
  measure_almost_everywhere V [set z | p z = 0].
Proof.
move=> [hm hr] hp hp0 hv.
have hlevel j : V [set z | j.+1%:R^-1 < p z] = 0%E.
  pose c : R := j.+1%:R^-1.
  have hc : 0 < c by rewrite invr_gt0 ltr0n.
  have hopen : open [set z : GB | c < p z].
    apply: (@open_comp GB R^o p [set t : R^o | c < t]); last exact: open_gt.
    by move=> z _; exact: hp.1 z.
  have hle := @radon_value_ge_measure R GB V hm hr p _ c hp
    (radon_open_measurable hr hopen) (ltW hc) (fun z hz => ltW hz) hp0.
  rewrite hv in hle.
  have hA0 := measure_nonnegative hm [set z : GB | c < p z].
  apply/eqP; rewrite eq_le hA0 andbT.
  move: hle hA0; case: (V _)=> [r| |] //.
  - by rewrite -EFinM !lee_fin pmulr_rle0.
  - by rewrite gt0_muley ?lte_fin.
rewrite /measure_almost_everywhere.
have -> : ~` [set z | p z = 0] = \bigcup_(j in [set: nat]) [set z | j.+1%:R^-1 < p z].
  apply/seteqP; split=> z.
  - move=> hz.
    have hpos : 0 < p z by rewrite lt_neqAle eq_sym hp0 andbT; apply/eqP.
    have hinv : 0 < (p z)^-1 by rewrite invr_gt0.
    have hb := archi_boundP (ltW hinv).
    exists (Num.Def.archi_bound (p z)^-1)=> //=.
    rewrite -[ltRHS]invrK ltf_pV2 ?posrE ?ltr0n //.
    by rewrite (lt_trans hb) // ltr_nat.
  - move=> [j _ hj] he; rewrite /= he in hj.
    by move: hj; rewrite ltNge invr_ge0 ler0n.
exact: (measure_null_countable_union hm (countableP _) (fun j _ => hlevel j)).
Qed.

(** Source for [allard_4_6_1]: Allard 4.6(1), p. 438: "Suppose f ∈ D(U),
    V ∈ V_k(U), spt ‖V‖ ⊂ {x : f(x) = 0} and ‖δV‖ is a Radon measure on U.
    Then S ⊂ kernel Df(x) for V almost all (x, S) ∈ G_k(U)"; here
    U = R^n, and S ⊂ kernel Df(x) means Df(x)(S(w)) = 0 for w ∈ R^n.
    Direct formalisation; blueprint al:4.6(1). *)
Theorem allard_4_6_1 (V : set GB -> \bar R) (f : E -> R^o)
    (Df : E -> Hom E R^o) :
  norm_class_all_orders hN hAbs setT f ->
  (forall x, has_norm_differential N abs setT f x (Df x)) ->
  compact (closure [set x : X | f x != 0]) ->
  is_varifold V -> (forall x, spt_weight V x -> f x = 0) ->
  is_radon_measure (total_first_variation V) ->
  measure_almost_everywhere V
    [set z : GB | forall w : E, Df z.1 ((set_val z.2 : Hom E E) w) = 0].
Proof.
move=> hf hD hc hV hzero hr.
have [hm hrV] := hV.
have [Dh hh] := coordinate_gradient_test_field hf hD hc.
pose h := coordinate_gradient Df.
pose Dg x := scalar_vector_product_linear_term (f x) (h x) (Df x) (Dh x).
have hg : is_first_variation_test_field setT (fun x => f x *: h x) Dg.
  exact: (test_field_product hf hD hh).
have hg0 : first_variation V Dg = 0.
  apply: (first_variation_vanishing_on_support hV hr hg)=> x hx.
  by rewrite (hzero x hx) scale0r.
pose q (z : GB) := Df z.1 ((set_val z.2 : Hom E E) (h z.1)).
have hq z : q z = dot ((set_val z.2 : Hom E E) (h z.1))
    ((set_val z.2 : Hom E E) (h z.1)).
  rewrite /q coordinate_gradientE (inner_symmetric P).
  by rewrite (allard_2_3_1 (projection_grassmannP z.2)).
have hspt : measure_almost_everywhere V [set z : GB | spt_weight V z.1].
  have [hmw hrw] := allard_3_1 hV.
  have h0 := radon_support_complement_null hmw hrw.
  rewrite varifold_weightE in h0.
  by rewrite /measure_almost_everywhere.
have hdvi z : spt_weight V z.1 -> dvi Dg z = q z.
  move=> hz.
  rewrite (@allard_first_variation_scalar_product_integrand R n k f h Df Dh z).
  by rewrite (hzero z.1 hz) mul0r add0r.
pose p (z : GB) := dvi Dg z - Num.min (dvi Dg z) 0.
have hpK : KB p := positive_part_K (first_variation_integrand_K k hg).
have hp0 z : 0 <= p z by rewrite /p subr_ge0 ge_min lexx.
have hpq z : spt_weight V z.1 -> p z = q z.
  move=> hz; have hq0 : 0 <= q z by rewrite hq; exact: euclidean_inner_nonnegative.
  by rewrite /p (hdvi z hz) (min_idPr hq0) subr0.
have hvalue : radon_value V p = 0.
  apply: radon_valueP.
  have hI := first_variation_integral hV hg.
  rewrite /has_simplified_first_variation_value hg0 in hI.
  apply: (measure_integral_almost_equal hm hI).
  apply: (measure_almost_everywhere_mono hm _ hspt)=> z hz.
  exists (dvi Dg z)%:E; split; first exact/real_total_integrand_graph.
  apply/real_total_integrand_graph.
  by rewrite (hpq z hz) (hdvi z hz).
have hpz := nonnegative_K_value_zero hV hpK hp0 hvalue.
have hboth : measure_almost_everywhere V
    ([set z : GB | spt_weight V z.1] `&` [set z | p z = 0]).
  rewrite /measure_almost_everywhere setCI.
  exact: (measure_null_union hm hspt hpz).
apply: (measure_almost_everywhere_mono hm _ hboth)=> z [hz hpz0] w.
have hS0 : (set_val z.2 : Hom E E) (h z.1) = 0.
  apply/eqP; rewrite -euclidean_inner_eq0 -hq -(hpq z hz) hpz0.
  by [].
rewrite coordinate_gradientE (inner_symmetric P).
rewrite -(allard_2_3_1 (projection_grassmannP z.2)) hS0.
exact: (bil0r (inner_bilinear P)).
Qed.

End ZeroSetTangency.
