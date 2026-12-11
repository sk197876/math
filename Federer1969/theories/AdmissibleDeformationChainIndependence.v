(** Federer (1969), 4.2.2, p. 398: if f, g and T are both u and v
    admissible, then H_u(f,g)T = H_v(f,g)T.  Federer: "This fact is
    obvious in the special case when u <= v, to which we reduce the
    general case replacing v by inf{u, v}."  For w <= u we compare the
    families h#([0,1] x (T restricted to {u > r})) and
    h#([0,1] x (T restricted to {w > r})): by the smaller domain lemma
    (AdmissibleDeformationChainIndependenceDomain.v) their difference is
    h#([0,1] x [T restricted to ({u > r} - {w > r})]), of mass at most the
    integral of |g - f| u^-m d||T|| over {u > r, w <= r}, which tends to
    0 because ||T||{w = 0} = 0 and ||T||(|g - f| u^-m) < oo. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP NormOpenDomainLaws ArchimedeanReciprocal
  ExtendedRealOrderLimit ExtendedRealOrderTopology CurrentDomain
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed NormalCurrentsUP FlatCurrentsUP
  CurrentMeasurableRestriction CurrentSlicesUP
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  PartialFunctionUP PartialExtendedOrderLoci MeasureUP MeasureBasic
  MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureDensity MeasureContinuityAbove SummableRealFunctionUP
  AdmissibleDeformationUP AdmissibleDeformationImage AdmissibleDeformationLimit
  AdmissibleDeformationSuperlevel AdmissibleDeformationPushforward
  AdmissibleDeformationIndependenceWeight AdmissibleDeformationIndependence
  AdmissibleDeformationChainImage AdmissibleDeformationChainLimit
  AdmissibleDeformationChainValue AdmissibleDeformationChainIndependenceDomain.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationChainIndependenceSmaller.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation UT := (current_domain R n Full).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation MY := (fun p => @CurrentMass.value R h2 k p FullY hFullY).
Variables u w : X -> R.
Hypothesis hu : is_admissible_weight u.
Hypothesis hw : is_admissible_weight w.
Hypothesis hwu : forall x, w x <= u x.
Variables f g : X -> Y.
Hypothesis hfu : is_admissible_function u f.
Hypothesis hgu : is_admissible_function u g.
Hypothesis hfw : is_admissible_function w f.
Hypothesis hgw : is_admissible_function w g.
Variable m : nat.
Variable T : C m.
Hypothesis hTu : is_admissible_degree_current u T.
Hypothesis hTw : is_admissible_degree_current w T.
Local Notation hT := hTu.1.1.1.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation weight := (real_total_integrand (fun z : UT =>
  NY (g (set_val z) - f (set_val z)) *
    admissible_weight_power u m (set_val z))).
Local Notation chi := (measure_with_density mu weight).
Local Notation Uu r := (@current_slice_strict_superlevel R n Full u r).
Local Notation Uw r := (@current_slice_strict_superlevel R n Full w r).
Local Notation hUu r := (@current_slice_strict_superlevel_measurable R h2 n Full
  hFull u (@admissible_weight_continuous R n u hu) m T hT r).
Local Notation hUw r := (@current_slice_strict_superlevel_measurable R h2 n Full
  hFull w (@admissible_weight_continuous R n w hw) m T hT r).
Local Notation Gu r := (@admissible_chain_image R h2 n k u hu f g hfu hgu m
  (@current_measurable_restriction R h2 n m Full hFull T hTu.1.1.1 (Uu r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u
      (@admissible_weight_continuous R n u hu) m T hTu.1.1.1 r))).
Local Notation Gw r := (@admissible_chain_image R h2 n k w hw f g hfw hgw m
  (@current_measurable_restriction R h2 n m Full hFull T hTw.1.1.1 (Uw r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull w
      (@admissible_weight_continuous R n w hw) m T hTw.1.1.1 r))).

Let hm : is_measure mu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).

Let hWeightPos :
    measure_almost_everywhere mu (partial_extended_nonnegative_locus weight).
Proof.
apply: (@measure_almost_everywhere_mono R UT mu hm setT _ _
  (measure_almost_everywhere_true hm))=> z _.
exists (NY (g (set_val z) - f (set_val z)) *
  admissible_weight_power u m (set_val z))%:E.
split; first exact/real_total_integrand_graph.
rewrite lee_fin.
exact: (@admissible_chain_weight_nonnegative R n k u hu f g m).
Qed.

(** Source for [admissible_chain_smaller_weight_density_small]: for
    w <= u, the integral of |g - f| u^-m d||T|| over
    {u > r} cap {w <= r} tends to 0 as r -> 0+, by 2.1.3(5), p. 54,
    since these sets decrease to a subset of {w = 0},
    ||T||{w = 0} = 0 and ||T||(|g - f| u^-m) < oo; Federer 4.2.2,
    pp. 397-398. *)
Lemma admissible_chain_smaller_weight_density_small (e : R) : 0 < e ->
  exists d : R, 0 < d /\ forall r : R, 0 < r -> r < d ->
    (chi (Uu r `&` ~` Uw r) <= e%:E)%E.
Proof.
move=> he.
have hpm := admissible_chain_density_measure hu f g hTu.
have [c hc] := admissible_chain_ball hfu hgu hTu.
pose t (j : nat) : R := j.+1%:R^-1.
pose F (j : nat) := Uu 0 `&` ~` Uw (t j).
have hFm j : measure_measurable chi (F j).
  apply: (measure_with_density_measurable hm hWeightPos).
  apply: (measure_measurable_intersection hm (hUu 0)).
  exact: measure_measurable_complement (hUw (t j)).
have hFdec i j : (i <= j)%N -> F j `<=` F i.
  move=> hij z [h0 hz]; split=> // hzi; apply: hz.
  apply: le_lt_trans _ hzi.
  by rewrite /t lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
have hF0 : (chi (F 0%N) < +oo)%E.
  exact: le_lt_trans (measure_mono hpm (@subsetT _ (F 0%N)))
    (admissible_chain_density_finite hu hTu hc).
have [_ [_ hLim]] := measure_continuity_above hpm hFm hFdec hF0.
have hcap : \bigcap_j F j `<=` [set z : UT | w (set_val z) = 0].
  move=> z hz; apply/eqP; rewrite eq_le hw.1 andbT leNgt; apply/negP=> hpos.
  have [j hj] := real_reciprocal_below hpos.
  by have [_ hj'] := hz j I; apply: hj'.
have hnull : chi (\bigcap_j F j) = 0%E.
  apply: (measure_null_subset hpm hcap).
  exact: (admissible_density_null hm hWeightPos (hTw.2 hT).1).
rewrite hnull in hLim.
have heE : (0 < e%:E)%E by rewrite lte_fin.
have [N hN'] := hLim e%:E heE.
exists (t N); split; first by rewrite /t invr_gt0 ltr0n.
move=> r hr hrN.
apply: le_trans (measure_mono hpm _) (ltW (hN' N (leqnn N))).
move=> z [hzu hzw]; split; first exact: lt_trans hr hzu.
by move=> hzN; apply: hzw; exact: lt_trans hrN hzN.
Qed.

(** Source for [admissible_chain_smaller_weight_difference]: for
    w <= u and r > 0, h#([0,1] x (T restricted to {u > r})) minus
    h#([0,1] x (T restricted to {w > r})) has mass at most the integral
    of |g - f| u^-m d||T|| over {u > r} cap {w <= r}, by the estimate of
    Federer 4.2.2, p. 397, used for the case u <= v on p. 398. *)
Lemma admissible_chain_smaller_weight_difference r : 0 < r ->
  (MY (1 + m)%N (Gu r - Gw r)%R <= chi (Uu r `&` ~` Uw r))%E.
Proof.
move=> hr.
have hWU : forall x, admissible_domain w x -> admissible_domain u x.
  by move=> x hx; apply: lt_le_trans hx (hwu x).
pose TB := @current_measurable_restriction R h2 n m Full hFull T hT (Uw r)
  (hUw r).
have hEw : @current_measurable_restriction R h2 n m Full hFull T hTw.1.1.1
    (Uw r) (@current_slice_strict_superlevel_measurable R h2 n Full hFull w
      (@admissible_weight_continuous R n w hw) m T hTw.1.1.1 r) = TB.
  exact: admissible_restriction_witness.
have hFlatB : @is_flat_current R h2 n m Full hFull TB.
  exact: (admissible_restriction_flat_mass (hN:=hTu.1) (hUw r)).1.
have hSptB : @current_support R h2 n Full hFull m TB `<=` admissible_domain w.
  exact: (@admissible_superlevel_domain R h2 n m w hw T hTu.1 r hr).
have hSptBu : @current_support R h2 n Full hFull m TB `<=` admissible_domain u.
  by move=> x /hSptB; exact: hWU.
rewrite hEw -(admissible_chain_image_smaller_domain hu hw hWU hfu hgu hfw hgw
  hFlatB hSptB).
rewrite -(admissible_chain_image_sub hfu hgu
  (admissible_superlevel_image_flat hu hTu hr)
  (admissible_restriction_flat hu hFlatB hSptBu)).
have hBA : Uw r `<=` Uu r.
  by move=> z hz; apply: lt_le_trans hz (hwu _).
have hD : measure_measurable mu (Uu r `&` ~` Uw r).
  apply: (measure_measurable_intersection hm (hUu r)).
  exact: measure_measurable_complement (hUw r).
rewrite /TB (admissible_restriction_nested_difference (hUu r) (hUw r) hBA hD).
exact: (@admissible_chain_restriction_mass R h2 n k u hu f g hfu hgu m T hTu
  _ hD r hr (@subIsetl _ _ _)).
Qed.

(** Source for [admissible_degree_deformation_chain_smaller_weight]: if
    w <= u and f, g, T are both u and w admissible, then
    H_u(f,g)T = H_w(f,g)T, the special case of the last assertion of
    Federer 4.2.2, p. 398. *)
Theorem admissible_degree_deformation_chain_smaller_weight :
  admissible_degree_deformation_chain hu hfu hgu hTu =
    admissible_degree_deformation_chain hw hfw hgw hTw.
Proof.
have [hLw _ _] := admissible_degree_deformation_chain_limit hw hfw hgw hTw.
rewrite {1}/admissible_degree_deformation_chain.
apply: admissible_limit_eq=> e he.
have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [d1 [hd1 h1]] := hLw _ he2.
have [d2 [hd2 h2']] := admissible_chain_smaller_weight_density_small he2.
exists (Num.min d1 d2); split; first by rewrite lt_min hd1 hd2.
move=> r hr hrd.
have hrd1 : r < d1 by apply: lt_le_trans hrd _; rewrite ge_min lexx.
have hrd2 : r < d2 by apply: lt_le_trans hrd _; rewrite ge_min lexx orbT.
apply: le_trans (admissible_mass_difference_triangle _ _ (Gw r)) _.
rewrite (admissible_mass_difference_symmetric (Gw r)).
apply: le_trans (leeD (h1 r hr hrd1)
  (le_trans (admissible_chain_smaller_weight_difference hr) (h2' r hr hrd2)))
  _.
by rewrite -EFinD lee_fin -splitr.
Qed.
End AdmissibleDeformationChainIndependenceSmaller.

Section AdmissibleDeformationChainIndependenceGeneral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Variables u v : X -> R.
Hypothesis hu : is_admissible_weight u.
Hypothesis hv : is_admissible_weight v.
Variables f g : X -> Y.
Hypothesis hfu : is_admissible_function u f.
Hypothesis hfv : is_admissible_function v f.
Hypothesis hgu : is_admissible_function u g.
Hypothesis hgv : is_admissible_function v g.

(** Source for [admissible_degree_deformation_chain_independent]: if f,
    g and T are both u and v admissible, then H_u(f,g)T = H_v(f,g)T,
    Federer 4.2.2, p. 398, by the case of comparable weights applied to
    u, inf{u, v} and to v, inf{u, v}. *)
Theorem admissible_degree_deformation_chain_independent m (T : C m)
    (hTu : is_admissible_degree_current u T)
    (hTv : is_admissible_degree_current v T) :
  admissible_degree_deformation_chain hu hfu hgu hTu =
    admissible_degree_deformation_chain hv hfv hgv hTv.
Proof.
have hw := admissible_weight_min_weight hu hv.
have hfw := admissible_function_smaller_weight hw
  (@admissible_weight_min_le_left R n u v) hfu.
have hgw := admissible_function_smaller_weight hw
  (@admissible_weight_min_le_left R n u v) hgu.
have hTw := admissible_degree_current_min hu hv hTu hTv.
rewrite (admissible_degree_deformation_chain_smaller_weight hu hw
  (@admissible_weight_min_le_left R n u v) hfu hgu hfw hgw hTu hTw).
by rewrite (admissible_degree_deformation_chain_smaller_weight hv hw
  (@admissible_weight_min_le_right R n u v) hfv hgv hfw hgw hTv hTw).
Qed.

(** Source for [admissible_deformation_chain_independent]: if f, g and
    the m dimensional current T are both u and v admissible, then
    H_u(f,g)T = H_v(f,g)T, Federer 4.2.2, p. 398. *)
Theorem admissible_deformation_chain_independent m (T : C m)
    (hTu : is_admissible_current u T) (hTv : is_admissible_current v T) :
  admissible_deformation_chain hu hfu hgu hTu =
    admissible_deformation_chain hv hfv hgv hTv.
Proof. exact: admissible_degree_deformation_chain_independent. Qed.
End AdmissibleDeformationChainIndependenceGeneral.
