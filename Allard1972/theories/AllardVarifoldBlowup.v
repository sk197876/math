(** Allard (1972), 3.4, printed pp. 430–431, for M = U = R^n: the varifold
    tangents VarTan(V, a) ([varifold_tangents]) and the blow-ups
    (μ_r ∘ τ_{-a})_# V of a varifold V at a ([varifold_blowup]). By 3.2(2),
    the numbers r^k ∫ α(r(x - a), S) dV(x, S) of Allard's definition are the
    integrals of α with respect to the blow-ups
    ([varifold_blowup_radon_value]); hence C ∈ VarTan(V, a) if and only if C
    is a weak limit of blow-ups with r → ∞ ([varifold_tangents_blowup]). The
    module also computes ‖(μ_r ∘ τ_{-a})_# V‖ B(0, s) = r^k ‖V‖ B(a, s / r)
    and the limit of these numbers when Θ^k(‖V‖, a) is a real number. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric Hom PartialFunctionUP MeasureUP MeasureBasic
  MeasurePushforward RadonMeasureUP BorelFunctionUP BorelFunctionBasic
  MeasureIntegralUP MeasureUpperIntegralScale MeasureIntegralScaleLaw
  MeasureIntegralGraphEquivalence MeasureFiniteCharacteristicIntegral
  MeasureScaleIntegral SummableRealFunctionUP RealMetricBackground
  MetricClosedBalls CompactSupportFunctionUP MetricDensities
  PositiveRadiusLimits PositiveRadiusFiniteApproximation EuclideanBallVolume
  EuclideanClosedBallCompact.
From Allard Require Import AllardImageVarifold AllardVarifoldScalings
  AllardWeakTopology AllardExtendedLimits.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Blowup.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation RnM := (inner_metric_space hBn).
Local Notation GB := (grassmann_bundle R n k).
Local Notation KB := (@compactly_supported_continuous_functions R GB).
Local Notation KX := (@compactly_supported_continuous_functions R RnM).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation alphak := (euclidean_unit_ball_volume R k).
Local Notation cb x r := (metric_closed_ball (x : RnM) r).

(** Source for [varifold_blowup]: Allard 3.4, p. 430, with 3.2(2): the
    varifold (μ_r ∘ τ_{-a})_# V, the image of V under [x ↦ r(x - a)].
    Definition. *)
Definition varifold_blowup (V : set GB -> \bar R) (a : Rn) (r : R) :
    set GB -> \bar R :=
  image_varifold (varifold_homothety r) (varifold_homothety_differential r)
    (image_varifold (fun x => varifold_translation (- a) x)
      (varifold_translation_differential (- a)) V).

(** Source for [varifold_blowup_varifold]: Allard 3.2, p. 430: for r > 0,
    (μ_r ∘ τ_{-a})_# V ∈ V_k(R^n). Supporting lemma. *)
Lemma varifold_blowup_varifold (V : set GB -> \bar R) (a : Rn) (r : R) :
  is_varifold V -> 0 < r -> is_varifold (varifold_blowup V a r).
Proof.
move=> hV hr; apply: allard_3_2_1_varifold;
  last exact: varifold_homothety_immersion.
exact: allard_3_2_1_varifold hV (varifold_translation_immersion _).
Qed.

(** Source for [image_varifold_affine_borel_integral]: Allard 3.2(1)–(2),
    p. 430: if F_♮(x, S) = (T(x), S) and the Jacobian is a positive constant
    c, then ∫ α dF_# V = c ∫ α(T(x), S) dV(x, S) for every real valued Borel
    function α, as an equivalence of integral values. Supporting lemma. *)
Lemma image_varifold_affine_borel_integral (F : Rn -> Rn) (DF : Rn -> Hom Rn Rn)
    (T : RnM -> RnM) (c : R) (V : set GB -> \bar R) (alpha : GB -> R)
      (a : \bar R) :
  is_varifold V -> is_proper_class_one_immersion F DF -> (0 < c)%R ->
  (forall z : GB, image_bundle_map F DF z = (T z.1, z.2)) ->
  (forall z : GB, image_bundle_jacobian DF z = c) ->
  is_borel_function (alpha : GB -> real_line_metric R) ->
  is_measure_integral (image_varifold F DF V) (real_total_integrand alpha)
    (c%:E * a)%E <->
    is_measure_integral V
      (real_total_integrand (fun z : GB => alpha (T z.1, z.2))) a.
Proof.
move=> hV hF hc hmap hJ ha; have hVm : is_measure V := varifold_measure hV.
have hc0 : (c != 0)%R by rewrite gt_eqF.
pose f := real_total_integrand (fun z : GB => alpha (T z.1, z.2)).
have hgraph z y : partial_function_graph
  (partial_extended_function_scale c f) z y <->
    partial_function_graph (real_total_integrand
      (fun z : GB => (alpha (image_bundle_map F DF z) * image_bundle_jacobian
        DF z)%R)) z y.
  rewrite /f real_total_scale_embedding_graph
    !real_total_integrand_graph hmap hJ.
  by rewrite mulrC.
have hi := @allard_3_2_1_integral R n k F DF V alpha hV hF ha (c%:E * a)%E.
have hs := @measure_integral_nonzero_scale_iff R GB V hVm c f a hc0.
etransitivity; first exact: hi.
split=> h.
- apply: (proj1 hs).
  exact: (measure_integral_graph_equivalent
    (fun z y => iff_sym (hgraph z y)) h).
- have hscaled : is_measure_integral V (partial_extended_function_scale c f)
  (c%:E * a)%E :=
    (proj2 hs) h.
  exact: (measure_integral_graph_equivalent hgraph hscaled).
Qed.

(** Source for [varifold_blowup_integral]: Allard 3.2(2) and 3.4, p. 430:
    ∫ α d(μ_r ∘ τ_{-a})_# V = r^k ∫ α(r(x - a), S) dV(x, S) for every real
    valued Borel function α on G_k(R^n), as an equivalence of integral
    values. Direct formalisation. *)
Lemma varifold_blowup_integral (V : set GB -> \bar R) (a : Rn) (r : R)
    (alpha : GB -> R) (c : \bar R) :
  is_varifold V -> 0 < r ->
  is_borel_function (alpha : GB -> real_line_metric R) ->
  is_measure_integral (varifold_blowup V a r) (real_total_integrand alpha)
    ((r ^+ k)%:E * c)%E <->
  is_measure_integral V
    (real_total_integrand (fun z : GB => alpha (r *: (z.1 - a), z.2))) c.
Proof.
move=> hV hr ha.
pose T := image_varifold (fun x => varifold_translation (- a) x)
  (varifold_translation_differential (- a)) V.
have hT : is_varifold T :=
  allard_3_2_1_varifold hV (varifold_translation_immersion (- a)).
have hH := @varifold_homothety_immersion R n r hr.
have h1 := @image_varifold_affine_borel_integral (varifold_homothety r)
  (varifold_homothety_differential r)
  (fun x : RnM => (varifold_homothety r x : RnM)) (r ^+ k) T alpha c hT hH
  (exprn_gt0 k hr) (fun z => @homothety_image_bundle_map R n k r z hr)
  (fun z => @homothety_image_jacobian R n k r z hr) ha.
pose beta (z : GB) : R := alpha (varifold_homothety r z.1, z.2).
have hb : is_borel_function (beta : GB -> real_line_metric R).
  have -> : beta = (alpha \o image_bundle_map (varifold_homothety r)
      (varifold_homothety_differential r)).
    by apply: funext=> z /=; rewrite homothety_image_bundle_map.
  apply: (borel_function_composition _ ha).
  apply: continuous_borel_function.
  exact: image_bundle_map_continuous (immersion_class_one hH)
    (immersion_injective hH).
have h2 := @image_varifold_affine_borel_integral
  (fun x => varifold_translation (- a) x)
  (varifold_translation_differential (- a))
  (fun x : RnM => ((x - a)%R : RnM)) 1 V beta c hV
  (varifold_translation_immersion (- a)) ltr01
  (fun z => @translation_image_bundle_map R n k (- a) z)
  (fun z => @translation_image_jacobian R n k (- a) z) hb.
rewrite mul1e in h2.
exact: (iff_trans h1 h2).
Qed.

(** Source for [varifold_blowup_radon_value]: Allard 3.4, p. 430: for
    α ∈ K(G_k(R^n)), ((μ_r ∘ τ_{-a})_# V)(α) = r^k ∫ α(r(x - a), S) dV(x, S).
    Direct formalisation. *)
Lemma varifold_blowup_radon_value (V : set GB -> \bar R) (a : Rn) (r : R)
    (alpha : GB -> R) :
  is_varifold V -> 0 < r -> KB alpha ->
  radon_value (varifold_blowup V a r) alpha =
    r ^+ k * radon_value V (fun z : GB => alpha (r *: (z.1 - a), z.2)).
Proof.
move=> hV hr ha.
have hB := varifold_blowup_varifold a hV hr.
have hi := radon_value_integral (varifold_measure hB) (varifold_radon hB) ha.
set J := radon_value (varifold_blowup V a r) alpha in hi *.
have hrk : 0 < r ^+ k := exprn_gt0 k hr.
have hJ : J%:E = ((r ^+ k)%:E * (J / r ^+ k)%:E)%E.
  by rewrite -EFinM mulrC divfK ?gt_eqF.
rewrite hJ in hi.
have h := (varifold_blowup_integral a (J / r ^+ k)%:E hV hr
  (continuous_borel_function ha.1)).1 hi.
by rewrite (radon_valueP h) mulrC divfK ?gt_eqF.
Qed.

(** Source for [varifold_blowup_weight]: Allard 3.2(2), p. 430:
    ‖(μ_r ∘ τ_{-a})_# V‖(A) = r^k ‖V‖ {x : r(x - a) ∈ A} for A ⊆ R^n.
    Direct formalisation. *)
Lemma varifold_blowup_weight (V : set GB -> \bar R) (a : Rn) (r : R)
    (A : set RnM) :
  is_varifold V -> 0 < r ->
  varifold_weight (varifold_blowup V a r) A =
    ((r ^+ k)%:E * varifold_weight V [set x : RnM | A (r *: (x - a))])%E.
Proof.
move=> hV hr.
have hT : is_varifold (image_varifold (fun x => varifold_translation (- a) x)
    (varifold_translation_differential (- a)) V) :=
  allard_3_2_1_varifold hV (varifold_translation_immersion (- a)).
rewrite /varifold_blowup (allard_3_2_2 hT hr).1 /measure_scale.
by rewrite /measure_pushforward (allard_3_2_2_translation (- a) hV).1.
Qed.

(** Source for [varifold_blowup_ball]: {x : r(x - a) ∈ B(0, s)} =
    B(a, s / r) for r > 0. Supporting lemma. *)
Lemma varifold_blowup_ball (a : Rn) (r s : R) : 0 < r ->
  [set x : RnM | cb 0 s (r *: (x - a))] = cb a (s / r).
Proof.
move=> hr; apply/seteqP; split=> x; rewrite /metric_closed_ball /=.
- rewrite !inner_metric_distanceE sub0r inner_normN inner_normZ gtr0_norm //.
  rewrite -(inner_normN hBn (x - a)) opprB ler_pdivlMr // mulrC.
  by [].
- rewrite !inner_metric_distanceE sub0r inner_normN inner_normZ gtr0_norm //.
  by rewrite -(inner_normN hBn (x - a)) opprB ler_pdivlMr // mulrC.
Qed.

(** Source for [varifold_blowup_ball_weight]: blueprint proof of
    al:3.4(1): ‖(μ_r ∘ τ_{-a})_# V‖ B(0, s) = r^k ‖V‖ B(a, s / r).
    Supporting lemma. *)
Lemma varifold_blowup_ball_weight (V : set GB -> \bar R) (a : Rn) (r s : R) :
  is_varifold V -> 0 < r ->
  varifold_weight (varifold_blowup V a r) (cb 0 s) =
    ((r ^+ k)%:E * varifold_weight V (cb a (s / r)))%E.
Proof.
by move=> hV hr; rewrite (varifold_blowup_weight _ _ hV hr)
  varifold_blowup_ball.
Qed.

(** Source for [varifold_lift_K]: blueprint proof of al:3.4(1): since
    G(n, k) is compact, f ∘ π ∈ K(G_k(R^n)) for f ∈ K(R^n). Supporting
    lemma. *)
Lemma varifold_lift_K (f : RnM -> R) : KX f -> KB (fun z : GB => f z.1).
Proof.
move=> [hf hc]; split.
- exact: (continuous_function_composition
    (@grassmann_bundle_point_continuous R n k) hf).
- apply: (real_function_compact_support_in_closed_set
    (K := pi @^-1` (real_function_support f))).
  + exact: (@grassmann_bundle_point_proper R n k) _ hc.
  + apply: (@preimage_closed _ _ pi (real_function_support f));
      last exact: real_function_support_closed.
    by move=> z _; exact: (@grassmann_bundle_point_continuous R n k).
  + by move=> z hz; exact: real_function_zero_off_support hz.
Qed.

(** Source for [varifold_weight_radon_value]: Allard 3.1, p. 429:
    ‖V‖(f) = V(f ∘ π) for f ∈ K(R^n). Supporting lemma. *)
Lemma varifold_weight_radon_value (V : set GB -> \bar R) (f : RnM -> R) :
  is_varifold V -> KX f ->
  radon_value (varifold_weight V) f = radon_value V (fun z : GB => f z.1).
Proof.
move=> hV hf; have [hWm hWr] := allard_3_1 hV.
have hi := radon_value_integral hWm hWr hf.
have h := (allard_3_1_weight_borel_integral hV
  (continuous_borel_function hf.1) _).1 hi.
by rewrite (radon_valueP h).
Qed.

(** Source for [varifold_weight_weak_cvg]: blueprint proof of al:3.4(1):
    if the varifolds V_i converge weakly to V, then ‖V_i‖ converges weakly
    to ‖V‖. Supporting lemma. *)
Lemma varifold_weight_weak_cvg (V_ : nat -> set GB -> \bar R)
    (V : set GB -> \bar R) :
  (forall i, is_varifold (V_ i)) -> is_varifold V ->
  (V_ : nat -> allard_weak_space R GB) @ \oo --> (V : allard_weak_space R GB) ->
  ((fun i => varifold_weight (V_ i)) : nat -> allard_weak_space R RnM) @ \oo -->
    (varifold_weight V : allard_weak_space R RnM).
Proof.
move=> hVi hV /allard_2_6_2_b h; apply/allard_2_6_2_b=> f hf.
rewrite (varifold_weight_radon_value hV hf).
have -> : (fun i => radon_value (varifold_weight (V_ i)) f) =
    (fun i => radon_value (V_ i) (fun z : GB => f z.1)).
  by apply: funext=> i; exact: varifold_weight_radon_value (hVi i) hf.
exact: h _ (varifold_lift_K hf).
Qed.

(** Source for [varifold_tangents]: Allard 3.4, p. 430, for M = U = R^n,
    where Tan(M, a) = R^n and j is the identity: VarTan(V, a) is the set of
    those C ∈ V_k(R^n) for which there are positive numbers r_1, r_2, …
    with lim_i r_i = ∞ and
    C(α) = lim_i r_i^k ∫ α(r_i(x - a), S) dV(x, S) for α ∈ K(G_k(R^n)).
    Definition. *)
Definition varifold_tangents (V : set GB -> \bar R) (a : Rn) :
    set (set GB -> \bar R) :=
  [set C | is_varifold C /\ exists r : nat -> R,
    [/\ forall i, 0 < r i, r i @[i --> \oo] --> +oo &
      forall alpha, KB alpha ->
        r i ^+ k * radon_value V (fun z : GB => alpha (r i *: (z.1 - a), z.2))
          @[i --> \oo] --> radon_value C alpha]].

(** Source for [varifold_tangents_blowup]: blueprint al:3.4 with Allard
    2.6(2)(b): C ∈ VarTan(V, a) if and only if C ∈ V_k(R^n) is the weak
    limit of (μ_{r_i} ∘ τ_{-a})_# V for positive numbers r_i with
    lim_i r_i = ∞. Supporting lemma. *)
Lemma varifold_tangents_blowup (V : set GB -> \bar R) (a : Rn)
    (C : set GB -> \bar R) : is_varifold V ->
  varifold_tangents V a C <->
  is_varifold C /\ exists r : nat -> R,
    [/\ forall i, 0 < r i, r i @[i --> \oo] --> +oo &
      ((fun i => varifold_blowup V a (r i)) : nat -> allard_weak_space R GB)
        @ \oo --> (C : allard_weak_space R GB)].
Proof.
move=> hV; split=> [[hC [r [hr hinf h]]]|[hC [r [hr hinf h]]]]; split=> //;
    exists r; split=> //.
- apply/allard_2_6_2_b=> alpha ha.
  have -> : (fun i => radon_value (varifold_blowup V a (r i)) alpha) =
      (fun i => r i ^+ k *
        radon_value V (fun z : GB => alpha (r i *: (z.1 - a), z.2))).
    by apply: funext=> i; exact: varifold_blowup_radon_value hV (hr i) ha.
  exact: h alpha ha.
- move=> alpha ha; move/allard_2_6_2_b: h=> /(_ alpha ha).
  have -> : (fun i => radon_value (varifold_blowup V a (r i)) alpha) =
      (fun i => r i ^+ k *
        radon_value V (fun z : GB => alpha (r i *: (z.1 - a), z.2))).
    by apply: funext=> i; exact: varifold_blowup_radon_value hV (hr i) ha.
  by [].
Qed.

(** Source for [varifold_blowup_ball_ratio]: blueprint proof of
    al:3.4(1): ‖(μ_r ∘ τ_{-a})_# V‖ B(0, s) is the product of α(k) s^k and
    the density quotient ‖V‖ B(a, ρ) / (α(k) ρ^k) at ρ = s / r. Supporting
    lemma. *)
Lemma varifold_blowup_ball_ratio (V : set GB -> \bar R) (a : Rn) (r s : R) :
  is_varifold V -> 0 < r -> 0 < s ->
  varifold_weight (varifold_blowup V a r) (cb 0 s) =
    (metric_ball_density k (varifold_weight V) (a : RnM) (s / r) *
      (alphak * s ^+ k)%:E)%E.
Proof.
move=> hV hr hs.
have hA : 0 < alphak * s ^+ k := metric_ball_density_denominator_positive k hs.
rewrite (varifold_blowup_ball_weight a s hV hr) /metric_ball_density.
have hd : 0 < alphak * (s / r) ^+ k.
  by apply: metric_ball_density_denominator_positive; exact: divr_gt0.
rewrite inver gt_eqF // -muleA -EFinM muleC; congr (_ * _)%E; congr (_%:E).
have hne : alphak * s ^+ k != 0 by rewrite gt_eqF.
rewrite exprMn exprVn [alphak * (_ / _)]mulrA invfM invrK mulrAC.
by rewrite mulVf // mul1r.
Qed.

(** Source for [varifold_blowup_ball_bound]: blueprint proof of
    al:3.4(1)(a): if Θ^{*k}(‖V‖, a) < ∞ and 0 < s < ∞, the numbers
    ‖(μ_r ∘ τ_{-a})_# V‖ B(0, s), 1 ≤ r < ∞, are bounded. For s / r below
    the radius δ supplied by the upper density the bound is c s^k; otherwise
    r ≤ s / δ and the bound is (s / δ)^k ‖V‖ B(a, s). Supporting lemma. *)
Lemma varifold_blowup_ball_bound (V : set GB -> \bar R) (a : Rn) (s : R) :
  is_varifold V ->
  (upper_metric_density k (varifold_weight V) (a : RnM) < +oo)%E -> 0 < s ->
  exists b : R, 0 <= b /\ forall r, 1 <= r ->
    (varifold_weight (varifold_blowup V a r) (cb 0%R s) <= b%:E)%E.
Proof.
move=> hV hup hs.
pose W := varifold_weight V.
have [hWm hWr] := allard_3_1 hV.
have hA : 0 < alphak * s ^+ k := metric_ball_density_denominator_positive k hs.
have [b0 hb0] : exists b0 : R, (positive_radius_upper_limit
    (metric_ball_density k W (a : RnM)) <= b0%:E)%E.
  move: hup; rewrite /upper_metric_density -/W.
  case: (positive_radius_upper_limit _)=> [x _| |_] //.
  - by exists x.
  - by exists 0; rewrite leNye.
have [d [hd hb]] := positive_radius_upper_finite_approximation hb0 ltr01.
have hfin : W (cb a s) \is a fin_num.
  rewrite ge0_fin_numE; last exact: (measure_nonnegative hWm).
  exact: (radon_compact_finite hWr
    (@euclidean_closed_metric_ball_compact R n (a : RnM) s)).
pose wS := fine (W (cb a s)).
have hwS : 0 <= wS by apply: fine_ge0; exact: (measure_nonnegative hWm).
exists (`|(b0 + 1) * (alphak * s ^+ k)| + (s / d) ^+ k * wS); split.
  by apply: addr_ge0=> //; apply: mulr_ge0=> //; apply: exprn_ge0;
    apply: divr_ge0; exact: ltW.
move=> r hr1; have hr : 0 < r by apply: lt_le_trans hr1.
case: (ltP (s / r) d)=> hsd.
- rewrite (varifold_blowup_ball_ratio a hV hr hs).
  apply: le_trans (_ : (_ <= ((b0 + 1) * (alphak * s ^+ k))%:E)%E) _.
    rewrite (EFinM (b0 + 1)); apply: lee_wpmul2r; first by rewrite lee_fin ltW.
    by apply: hb; rewrite divr_gt0.
  rewrite lee_fin; apply: le_trans (ler_norm _) _.
  by rewrite lerDl; apply: mulr_ge0=> //; apply: exprn_ge0; apply: divr_ge0;
    exact: ltW.
- rewrite (varifold_blowup_ball_weight a s hV hr).
  have hrle : r <= s / d.
    by move: hsd; rewrite ler_pdivlMr // mulrC -ler_pdivlMr.
  have hsub : cb a (s / r) `<=` cb a s.
    move=> x; rewrite /metric_closed_ball /= => h; apply: le_trans h _.
    by rewrite ler_pdivrMr // ler_peMr // ltW.
  have hr0 : 0 <= r := ltW hr.
  have hsd0 : 0 <= s / d by apply: divr_ge0; exact: ltW.
  have hpow : r ^+ k <= (s / d) ^+ k by apply: lerXn2r; rewrite ?nnegrE.
  apply: le_trans (_ : (_ <= ((s / d) ^+ k * wS)%:E)%E) _.
    rewrite EFinM /wS fineK //; apply: lee_pmul.
    + by rewrite lee_fin exprn_ge0 // ltW.
    + exact: (measure_nonnegative hWm).
    + by rewrite lee_fin.
    + exact: (measure_mono hWm hsub).
  by rewrite lee_fin lerDr.
Qed.

(** Source for [varifold_blowup_density_cvg]: blueprint proof of
    al:3.4(1)(b): if Θ^k(‖V‖, a) = θ ∈ R and r_i → ∞, then
    ‖(μ_{r_i} ∘ τ_{-a})_# V‖ B(0, s) = r_i^k ‖V‖ B(a, s / r_i) → θ α(k) s^k
    for 0 < s < ∞. Supporting lemma. *)
Lemma varifold_blowup_density_cvg (V : set GB -> \bar R) (a : Rn)
    (r : nat -> R) (th s : R) :
  is_varifold V -> (forall i, 0 < r i) -> r i @[i --> \oo] --> +oo ->
  upper_metric_density k (varifold_weight V) (a : RnM) = th%:E ->
  lower_metric_density k (varifold_weight V) (a : RnM) = th%:E -> 0 < s ->
  ((fun i => varifold_weight (varifold_blowup V a (r i)) (cb 0 s)) :
      nat -> \bar R) @ \oo --> (th * (alphak * s ^+ k))%:E.
Proof.
move=> hV hr hinf hup hlo hs.
pose W := varifold_weight V.
have hA : 0 < alphak * s ^+ k := metric_ball_density_denominator_positive k hs.
have hform i : varifold_weight (varifold_blowup V a (r i)) (cb 0 s) =
    (metric_ball_density k W (a : RnM) (s / r i) * (alphak * s ^+ k)%:E)%E.
  exact: varifold_blowup_ball_ratio hV (hr i) hs.
have hsmall (d : R) : 0 < d -> \forall i \near \oo, 0 < s / r i < d.
  move=> hd; have /cvgryPgt /(_ (s / d)) := hinf.
  apply: filterS=> i hi; rewrite divr_gt0 //=.
  by rewrite ltr_pdivrMr // mulrC -ltr_pdivrMr.
have hl : (th%:E <= positive_radius_lower_limit
    (metric_ball_density k W (a : RnM)))%E.
  by rewrite -/(lower_metric_density k W (a : RnM)) hlo.
have hu : (positive_radius_upper_limit
    (metric_ball_density k W (a : RnM)) <= th%:E)%E.
  by rewrite -/(upper_metric_density k W (a : RnM)) hup.
apply: ereal_cvg_eventual_bounds=> c hc.
- pose e := (th * (alphak * s ^+ k) - c) / (alphak * s ^+ k) / 2.
  have he : 0 < e by rewrite !divr_gt0 // subr_gt0.
  have [d [hd hb]] := positive_radius_lower_finite_approximation hl he.
  apply: filterS (hsmall d hd)=> i hi.
  have heA : e * (alphak * s ^+ k) = (th * (alphak * s ^+ k) - c) / 2.
    by rewrite /e mulrAC divfK // gt_eqF.
  rewrite hform; apply: lt_le_trans
    (_ : ((th - e) * (alphak * s ^+ k))%:E <= _)%E.
    rewrite lte_fin mulrBl heA.
    by move: hc; set T := th * (alphak * s ^+ k)=> hc; lra.
  rewrite (EFinM (th - e)); apply: lee_wpmul2r; first by rewrite lee_fin ltW.
  exact: hb _ hi.
- pose e := (c - th * (alphak * s ^+ k)) / (alphak * s ^+ k) / 2.
  have he : 0 < e by rewrite !divr_gt0 // subr_gt0.
  have [d [hd hb]] := positive_radius_upper_finite_approximation hu he.
  apply: filterS (hsmall d hd)=> i hi.
  have heA : e * (alphak * s ^+ k) = (c - th * (alphak * s ^+ k)) / 2.
    by rewrite /e mulrAC divfK // gt_eqF.
  rewrite hform; apply: le_lt_trans
    (_ : (_ <= ((th + e) * (alphak * s ^+ k))%:E)%E) _.
    rewrite (EFinM (th + e)); apply: lee_wpmul2r; first by rewrite lee_fin ltW.
    exact: hb _ hi.
  rewrite lte_fin mulrDl heA.
  by move: hc; set T := th * (alphak * s ^+ k)=> hc; lra.
Qed.

End Blowup.
