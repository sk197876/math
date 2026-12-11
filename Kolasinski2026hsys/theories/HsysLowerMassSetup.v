(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    4.1 (mr:DGPR), last paragraph, and the proof of 4.6 (lem:lower-mass),
    lines 1011–1100 of the manuscript: supporting material.

    - The constant Γ_κ of 4.1 ([hsys_Gamma]): the constant Γ of 4.1 for
      m = n, d = n + 1, Ψ = Ψ_κ and the bounds λ >= (2κ²)^{-1},
      Λ <= 1 of 2.8.
    - min{r, h^{-1}} with h^{-1} = ∞ if h = 0 ([hsys_min_inv]), as in the
      statement of 4.6.
    - Integrals over E ∩ M with respect to H^n ⌞ (E ∩ M) as integrals
      with respect to H^n ⌞ M of functions vanishing off E (Federer
      2.1.2, p. 54, and 2.4.10, p. 85); integrals of functions which
      agree on M (Federer 2.4.4(5), p. 82). These are the steps from
      3.10(structure) to (lower-mass:rep) and to the estimates of the
      proof of 4.6.
    - Continuity and supports of the products φ F, φ g and Dφ · g of the
      proof of 4.6: φ is a function of class 1 with compact support,
      F, g are continuous with compact support (Federer 2.5.13, p. 106,
      3.1.1, pp. 209–210, and 4.1.5, p. 349). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormMetricJointScale
  RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerProductUP InnerNormInequalities
  HilbertFormCompactness HomInner EuclideanHomInnerCharts
  NormDifferentialUP NormDifferentialLocal NormDifferentialLinear
  NormDifferentialDirectional NormClassOneUP NormClassZeroTopology
  TopologicalProductMaps ScalarSignBorel ExtendedRealOrderTopology
  DifferentialGradientUP
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  PartialExtendedOrderLoci MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence RestrictedIntegralIdentity
  MeasurableFunctionUP MeasureAbsoluteSummability PartialAbsolutePartsGraph
  SummableRealFunctionUP FunctionLatticeUP CompactSupportFunctionUP
  ContinuousVectorFamily CompactContinuousVectorFields.
From DPGPR Require Import DgprHomNorms DgprMainCutoff.
From Kolasinski2026 Require Import HsysCompactMaps HsysDgpr.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Constants.
Variable R : realType.

(** Source for [hsys_Gamma]: Kolasiński (2026), 4.1 (mr:DGPR), last
    paragraph: for m = n, d = n + 1 and Ψ = Ψ_κ, 2.8 gives
    λ >= (2κ²)^{-1} and Λ <= 1, and Γ_κ is the corresponding constant Γ
    of 4.1; it depends only on n and κ ([hsys_dgpr_constant] with the
    bounds λ = (2κ²)^{-1}, Λ = 1). *)
Definition hsys_Gamma (n : nat) (kappa : R) : R :=
  hsys_dgpr_constant n.+1 (2 * kappa ^+ 2)^-1 1.

(** Source for [hsys_Gamma_gt0]: Kolasiński (2026), 4.1: 0 < Γ_κ < ∞
    ([hsys_dgpr_constant_gt0]). *)
Lemma hsys_Gamma_gt0 (n : nat) (kappa : R) : 0 < hsys_Gamma n kappa.
Proof. exact: hsys_dgpr_constant_gt0. Qed.

(** Source for [hsys_min_inv]: Kolasiński (2026), 4.6 (lem:lower-mass):
    min{r, h^{-1}}, where h^{-1} = ∞ if h = 0. *)
Definition hsys_min_inv (r h : R) : R :=
  if h == 0 then r else Num.min r h^-1.

(** Source for [hsys_min_inv_gt0]: Kolasiński (2026), 4.6 and 4.7:
    min{r, h^{-1}} > 0 for r > 0 and h >= 0. *)
Lemma hsys_min_inv_gt0 (r h : R) : 0 < r -> 0 <= h -> 0 < hsys_min_inv r h.
Proof.
move=> hr hh; rewrite /hsys_min_inv; case: eqP => // /eqP h0.
by rewrite lt_min hr invr_gt0 lt_def h0 hh.
Qed.

End Constants.

Section RestrictedIntegrals.
Variables (R : realType) (S : choiceType).

(** Source for [hsys_restrict_restrict]: Federer 2.1.2, p. 54:
    (μ ⌞ M) ⌞ E = μ ⌞ (E ∩ M). *)
Lemma hsys_restrict_restrict (mu : set S -> \bar R) (M E : set S) :
  measure_restrict (measure_restrict mu M) E = measure_restrict mu (E `&` M).
Proof.
apply: funext => A; rewrite /measure_restrict; congr mu.
by rewrite setIA [M `&` E]setIC.
Qed.

(** Source for [hsys_restrict_integral_iff]: Federer 2.1.2, p. 54, and
    2.4.10, p. 85 ([restricted_integral_zero_extension_iff]): if E is μ
    measurable and g equals f on E and 0 off E, then
    ∫ f d(μ ⌞ (E ∩ M)) = ∫ g d(μ ⌞ M). *)
Lemma hsys_restrict_integral_iff (mu : set S -> \bar R) (M E : set S)
    (f g : S -> R) (c : \bar R) :
  is_measure mu -> measure_measurable mu E ->
  (forall y, E y -> g y = f y) -> (forall y, ~ E y -> g y = 0) ->
  is_measure_integral (measure_restrict mu (E `&` M)) (real_total_integrand f)
    c <->
  is_measure_integral (measure_restrict mu M) (real_total_integrand g) c.
Proof.
move=> hm hE hon hoff.
have hMm := measure_restrict_is_measure hm M.
rewrite -hsys_restrict_restrict.
rewrite (restricted_integral_zero_extension_iff hMm _ _
  (measure_restrict_measurable M hE)).
have hgr x z : partial_function_graph (partial_function_zero_extension
    (0 : extended_real_line R) E (real_total_integrand f)) x z <->
    partial_function_graph (real_total_integrand g) x z.
  rewrite partial_function_zero_extension_graph !real_total_integrand_graph.
  have [hx|hx] := pselect (E x).
    rewrite hon //; split; last by left.
    by case=> [[_ ->]|[]].
  rewrite hoff //; split; first by case=> [[]|[_ ->]].
  by move=> <-; right.
by split; apply: measure_integral_graph_equivalent => x z; rewrite hgr.
Qed.

(** Source for [hsys_restrict_le]: Federer 2.1.2, p. 54, and 2.3.1,
    p. 72: (μ ⌞ M)(R^d ∖ M) = 0, so a pointwise inequality on M holds
    μ ⌞ M almost everywhere. *)
Lemma hsys_restrict_le (mu : set S -> \bar R) (M : set S) (f g : S -> R) :
  is_measure mu -> (forall y, M y -> f y <= g y) ->
  measure_almost_everywhere (measure_restrict mu M)
    (partial_extended_le_locus (real_total_integrand f)
      (real_total_integrand g)).
Proof.
move=> hm hfg; have hMm := measure_restrict_is_measure hm M.
have hM : measure_almost_everywhere (measure_restrict mu M) M.
  by rewrite /measure_almost_everywhere /measure_restrict setICr
    (measure_empty hm).
apply: (measure_almost_everywhere_mono hMm _ hM) => y hy.
exists (f y)%:E, (g y)%:E; split; first exact/real_total_integrand_graph.
by split; [exact/real_total_integrand_graph | rewrite lee_fin hfg].
Qed.

End RestrictedIntegrals.

(** Source for [hsys_mul_support]: Federer 2.5.13, p. 106:
    spt(φ w) ⊆ spt φ for a real function φ and a map w into a vector
    space. *)
Lemma hsys_mul_support (R : realType) (T : topologicalType) (W : lmodType R)
    (phi : T -> R) (w : T -> W) :
  closure [set y | phi y *: w y <> 0] `<=` closure [set y | phi y <> 0].
Proof. by apply: closureS => y hy hz; apply: hy; rewrite hz scale0r. Qed.

(** Source for [hsys_restrict_dominated_summable]: Federer 2.4.9, p. 85,
    last sentence of the proof, and 2.1.2, p. 54: a μ ⌞ M measurable
    real function f with |f| <= g on M, g being μ ⌞ M summable, is
    μ ⌞ M summable, since (μ ⌞ M)(X ∖ M) = 0. *)
Lemma hsys_restrict_dominated_summable (R : realType) (S : choiceType)
    (mu : set S -> \bar R) (M : set S) (f g : S -> R) :
  is_measure mu ->
  is_measure_measurable_function (measure_restrict mu M)
    (real_total_integrand f) ->
  summable_real_functions (measure_restrict mu M) g ->
  (forall y, M y -> `|f y| <= g y) ->
  summable_real_functions (measure_restrict mu M) f.
Proof.
move=> hm hf hg hfg; have hMm := measure_restrict_is_measure hm M.
have hM : measure_almost_everywhere (measure_restrict mu M) M.
  by rewrite /measure_almost_everywhere /measure_restrict setICr
    (measure_empty hm).
have hdom : measure_almost_everywhere (measure_restrict mu M)
    (partial_extended_le_locus
      (partial_extended_function_absolute_value (real_total_integrand f))
      (real_total_integrand g)).
  apply: (measure_almost_everywhere_mono hMm _ hM) => y hy.
  exists (`|f y|)%:E, (g y)%:E; split.
    exists (f y)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first exact/real_total_integrand_graph.
  by rewrite lee_fin; exact: hfg.
exact: (measure_dominated_summable hMm hf hg hdom).1.
Qed.

Section ProductMaps.
Variables (R : realType) (d : nat).
Local Notation Y := (R_n R d).
Local Notation hY := (@euclidean_inner_productP R d).
Local Notation heY := (@coordinate_basisP R d).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation NTY := (real_norm_metric_space hNY).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation dotY := (@euclidean_inner_product R d).
Local Notation NH := (hom_norm hY hY heY).
Local Notation hNH := (inner_norm_real_norm (hom_inner_productP hY hY heY)).
Local Notation HT := (real_norm_metric_space hNH).

(** Source for [hsys_class_one_scalar_continuous]: Federer 3.1.1,
    p. 210: a real function of class 1 on R^d is continuous. *)
Lemma hsys_class_one_scalar_continuous (phi : Y -> R)
    (Dphi : Y -> Hom Y R^o) :
  is_norm_class_one_field NY NS setT phi Dphi ->
  continuous (phi : NTY -> real_line_metric R).
Proof.
move=> hphi y.
apply: continuous_comp _ (@scalar_norm_real_identity_continuous R (phi y)).
exact: (@norm_class_zero_continuous_at R Y R^o NY NS hNY GS setT phi y
  (norm_class_one_zero hphi) Logic.I).
Qed.

(** Source for [hsys_compact_maps_mul]: Federer 2.5.13, p. 106, and
    4.1.5, p. 349: if φ is a continuous real function on R^d with
    compact support and w : R^d -> W is continuous, then
    φ w ∈ K(R^d, W), since spt(φ w) ⊆ spt φ. *)
Lemma hsys_compact_maps_mul (W : lmodType R) (NW : W -> R)
    (hNW : is_real_norm NW) (phi : Y -> R) (w : Y -> W) :
  continuous (phi : NTY -> real_line_metric R) ->
  compact (closure [set y : NTY | phi y <> 0]) ->
  continuous (w : NTY -> real_norm_metric_space hNW) ->
  hsys_compact_maps hNW (fun y => phi y *: w y).
Proof.
move=> hphi hK hw; split.
  move=> y; have hp := topological_pair_continuous hphi hw.
  exact: continuous_comp (hp y)
    (@real_norm_metric_joint_scale_continuous R W NW hNW _).
rewrite (@compact_vector_norm_support_identity R NTY _ _ hNW).
apply: (subclosed_compact _ hK); first exact: closed_closure.
by apply: closureS => y hy hz; apply: hy; rewrite hz scale0r.
Qed.

(** Source for [hsys_scalar_differential_zero]: Federer 3.1.1, p. 209:
    if φ is of class 1 and y ∉ spt φ, then φ vanishes on the open
    neighbourhood R^d ∖ spt φ of y, so that Dφ(y) = 0 by uniqueness of
    the differential. *)
Lemma hsys_scalar_differential_zero (phi : Y -> R) (Dphi : Y -> Hom Y R^o)
    (y : Y) :
  is_norm_class_one_field NY NS setT phi Dphi ->
  ~ closure [set z : NTY | phi z <> 0] y -> Dphi y = 0.
Proof.
move=> hphi hy.
pose O := ~` closure [set z : NTY | phi z <> 0].
have hO : open (O : set NTY) by apply: closed_openC; exact: closed_closure.
have hOy : O y by [].
have [e he hball] := proj1 (metricType_numDomainType.nbhs_mdistP (y : NTY) O)
  (open_nbhs_nbhs (conj hO hOy)).
have hint : norm_domain_interior NY O y.
  exists e; split=> // h hh; apply: hball.
  by rewrite /= real_norm_metric_distanceE opprD addNKr
    (real_seminorm_negate hNY.1).
have hg0 x : O x -> phi x = 0.
  move=> hx; apply: contrapT => hne; apply: hx; exact: subset_closure.
have hD := norm_class_one_differential hphi (Logic.I : setT y).
have hDO := norm_differential_restrict (fun _ _ => Logic.I) hint hD.
have hD0 := @norm_differential_domain_agreement R Y R^o NY NS hNY O phi
  (fun _ => 0) y (Dphi y) hg0 hDO.
have hc := @norm_differential_constant R Y R^o NY NS hNY GS O y 0 hint.
exact: (norm_differential_unique hNY GS hD0 hc).
Qed.

(** Source for [hsys_rank_one_continuous]: Federer 3.1.1, p. 210, and
    1.7.9, p. 35: if Dφ is a field of linear maps continuous in the
    operator norm, with gradients grad φ(y) (Federer 3.1.1, p. 209), and
    g : R^d -> R^d is continuous, then y ↦ Dφ(y) · g(y) (the rank one
    map of Kolasiński (2026), 2.1, Allard 2.3(4)) is continuous for the
    norm |·| of Hom(R^d, R^d), since
    (Dφ(y) · g(y) - Dφ(a) · g(a))(v)
      = (Dφ(y) - Dφ(a))(v) g(y) + Dφ(a)(v) (g(y) - g(a))
    and |F| <= d^{1/2} sup {|F(v)| : |v| <= 1} ([dgpr_hom_norm_le]). *)
Lemma hsys_rank_one_continuous (Dphi : Y -> Hom Y R^o) (gphi g : Y -> Y) :
  norm_field_continuous NY NS setT Dphi ->
  (forall y, is_differential_gradient dotY (Dphi y) (gphi y)) ->
  continuous (g : NTY -> NTY) ->
  continuous (fun y : NTY => (dgpr_rank_one (Dphi y) (g y) : HT)).
Proof.
move=> hD hgr hg a0 A hA.
pose RO y := dgpr_rank_one (Dphi y) (g y).
have [e he hball] := proj1 (metricType_numDomainType.nbhs_mdistP
  (RO a0 : HT) A) hA.
pose c : R := Num.sqrt d%:R + 1.
have hc : 0 < c by have := sqrtr_ge0 (d%:R : R); rewrite /c; lra.
pose G : R := NY (g a0) + 1.
have hG : 0 < G by have := inner_norm_nonnegative hY (g a0); rewrite /G; lra.
pose Ga : R := NY (gphi a0) + 1.
have hGa : 0 < Ga.
  by have := inner_norm_nonnegative hY (gphi a0); rewrite /Ga; lra.
pose e1 : R := e / (2 * c * G).
have he1 : 0 < e1 by rewrite divr_gt0 // !mulr_gt0.
pose eta : R := Num.min 1 (e / (2 * c * Ga)).
have heta : 0 < eta by rewrite lt_min ltr01 divr_gt0 // !mulr_gt0.
have [d1 [hd1 hb1]] := hD a0 Logic.I e1 he1.
have [d2 hd2 hb2] : exists2 d2 : R, 0 < d2 &
    forall y, NY (a0 - y) < d2 -> NY (g a0 - g y) < eta.
  have hn : nbhs (g a0 : NTY) [set z : NTY | mdist (g a0 : NTY) z < eta].
    by apply/(metricType_numDomainType.nbhs_mdistP (g a0 : NTY) _);
      exists eta.
  have hn' : nbhs (a0 : NTY)
      ((g : NTY -> NTY) @^-1` [set z : NTY | mdist (g a0 : NTY) z < eta]).
    exact: hg a0 _ hn.
  have [d2 hd2 hsub] := proj1 (metricType_numDomainType.nbhs_mdistP
    (a0 : NTY) _) hn'.
  by exists d2.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP (a0 : NTY) _)).
exists (Num.min d1 d2); first by rewrite /= lt_min hd1 hd2.
move=> y; rewrite /= real_norm_metric_distanceE lt_min => /andP[hy1 hy2].
apply: hball; rewrite /= real_norm_metric_distanceE.
have hya : NY (y - a0) < d1 by rewrite (real_seminorm_subtract hNY.1).
have hb1' := hb1 (y - a0) Logic.I hya.
rewrite (addrC a0 (y - a0)) subrK in hb1'.
have hgy := hb2 y hy2.
have hgyG : NY (g y) <= G.
  have e0 : g y = g a0 - (g a0 - g y) by rewrite opprB addrC subrK.
  rewrite e0; apply: le_trans (inner_norm_triangle hY _ _) _.
  rewrite inner_normN /G lerD2l.
  by apply: le_trans (ltW hgy) _; rewrite ge_min lexx.
have hgye : NY (g y - g a0) <= e / (2 * c * Ga).
  rewrite (real_seminorm_subtract hNY.1); apply: le_trans (ltW hgy) _.
  by rewrite ge_min lexx orbT.
have hv v : NY ((RO y - RO a0) v) <= e / c * NY v.
  have -> : (RO y - RO a0) v = RO y v - RO a0 v by [].
  rewrite /RO !dgpr_rank_oneE.
  have e2 : Dphi y v *: g y - Dphi a0 v *: g a0 =
      (Dphi y v - Dphi a0 v) *: g y + Dphi a0 v *: (g y - g a0).
    by rewrite scalerBl scalerBr addrA subrK.
  rewrite e2; apply: le_trans (inner_norm_triangle hY _ _) _.
  rewrite !inner_normZ.
  have hv0 := inner_norm_nonnegative hY v.
  have h1 : `|Dphi y v - Dphi a0 v| * NY (g y) <= e1 * NY v * G.
    apply: ler_pM => //; first exact: inner_norm_nonnegative.
    exact: hb1' v.
  have h2 : `|Dphi a0 v| * NY (g y - g a0) <=
      NY v * Ga * (e / (2 * c * Ga)).
    apply: ler_pM => //; first exact: inner_norm_nonnegative.
    rewrite hgr; apply: le_trans (inner_cauchy hY _ _) _.
    apply: ler_wpM2l => //; rewrite /Ga; lra.
  apply: le_trans (lerD h1 h2) _.
  have e3 : e1 * NY v * G + NY v * Ga * (e / (2 * c * Ga)) = e / c * NY v.
    rewrite /e1; field; rewrite /G /Ga /c.
    by rewrite !gt_eqF // ?mulr_gt0.
  by rewrite e3.
have hn0 : 0 <= e / c by rewrite divr_ge0 // ltW.
have hRO := dgpr_hom_norm_le hn0 hv.
rewrite (real_seminorm_subtract hNH.1); apply: le_lt_trans hRO _.
rewrite /c mulrA ltr_pdivrMr // mulrDr mulr1 [e * _]mulrC.
by rewrite ltrDl.
Qed.

End ProductMaps.
