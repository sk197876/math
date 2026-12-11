(** Federer (1969), 4.2.2, p. 398: if f and T are both u and v
    admissible, then f_{#u}T = f_{#v}T.  Federer: "This fact is obvious
    in the special case when u <= v, to which we reduce the general case
    replacing v by inf{u, v}."  For w <= u we compare the families
    f#(T restricted to {u > r}) and f#(T restricted to {w > r}): their
    difference is f#[T restricted to ({u > r} - {w > r})], of mass at most
    the integral of u^-m d||T|| over {u > r, w <= r}, which tends to 0
    because ||T||{w = 0} = 0.  The images from the open sets {u > 0}
    and {w > 0} agree by 4.1.14, p. 371. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP NormOpenDomainLaws ArchimedeanReciprocal
  ExtendedRealOrderLimit ExtendedRealOrderTopology CurrentDomain
  CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  NormalCurrentsUP FlatCurrentsUP CurrentOpenRestriction
  CurrentOpenRestrictionSupport CurrentOpenRestrictionTransitive
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzSourceNeighbourhood CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentMeasurableRestrictionIntersection
  CurrentMeasurableRestrictionWhole CurrentSlicesUP
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  PartialFunctionUP PartialZeroExtension PartialExtendedOrderLoci MeasureUP
  MeasureBasic MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureDensity MeasureSubsetIntegral MeasureContinuityAbove
  MeasureUpperAlmostEquality SummableRealFunctionUP AdmissibleDeformationUP
  AdmissibleDeformationImageMass AdmissibleDeformationImage
  AdmissibleDeformationLimit AdmissibleDeformationSuperlevel
  AdmissibleDeformationPushforward AdmissibleDeformationPushforwardValue
  AdmissibleDeformationIndependenceWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [admissible_density_null]: psi(A) = 0 whenever
    mu(A) = 0, for psi the measure with density h with respect to mu,
    Federer 2.4.10, p. 85, used in 4.2.2, p. 398. *)
Lemma admissible_density_null (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (h : partial_function X (extended_real_line R))
    (hpos : measure_almost_everywhere mu (partial_extended_nonnegative_locus h))
    (A : set X) :
  mu A = 0%E -> measure_with_density mu h A = 0%E.
Proof.
move=> hA.
have hpm := measure_with_density_is_measure hm hpos.
apply: (eq_trans _ (measure_empty hpm)).
rewrite !(measure_with_density_laws mu h) /measure_subset_upper_integral.
apply: (measure_upper_integral_almost_equal hm).
have hC : measure_almost_everywhere mu (~` A).
  by rewrite /measure_almost_everywhere setCK.
apply: (measure_almost_everywhere_mono hm _ hC)=> x hx.
exists 0%E; split; apply/partial_function_zero_extension_graph; right.
  by split.
by split.
Qed.

Section AdmissibleDeformationIndependenceRestriction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m Full
  hFull).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation restr T hT A hA :=
  (@current_measurable_restriction R h2 n m Full hFull T hT A hA).

(** Source for [admissible_restriction_witness]: the restriction of
    T to a ||T|| measurable set A does not depend on the chosen
    representation of T, Federer 4.1.7, p. 356; used to compare the
    families of Federer 4.2.2, p. 398. *)
Lemma admissible_restriction_witness (T : C) (hT hT' : Rep T) (A : set UT)
    (hA : measure_measurable (mu T hT) A)
    (hA' : measure_measurable (mu T hT') A) :
  restr T hT A hA = restr T hT' A hA'.
Proof.
move: hA'; have -> : hT' = hT := Prop_irrelevance _ _.
by move=> hA'; rewrite (Prop_irrelevance hA' hA).
Qed.

(** Source for [admissible_restriction_nested_difference]: for
    ||T|| measurable sets B contained in A,
    T restricted to A minus T restricted to B is T restricted to A - B,
    Federer 4.1.7, p. 356, as in the identity
    f#(T restricted to U_s) - f#(T restricted to U_r) =
    f#[T restricted to (U_s - U_r)] of 4.2.2, p. 397. *)
Lemma admissible_restriction_nested_difference (T : C) (hT : Rep T)
    (A B : set UT) (hA : measure_measurable (mu T hT) A)
    (hB : measure_measurable (mu T hT) B) (hBA : B `<=` A)
    (hD : measure_measurable (mu T hT) (A `&` ~` B)) :
  restr T hT A hA - restr T hT B hB = restr T hT (A `&` ~` B) hD.
Proof.
have hS := @current_measurable_restriction_representable R h2 n m Full hFull
  T hT A hA.
pose nu := @NormalisedCurrent.measure R h2 n m Full hFull (restr T hT A hA) hS.
have hA1 : measure_measurable nu B.
  exact: (@current_measurable_restriction_set_measurable R h2 n m Full hFull
    T hT A hA hS B hB).
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).
have hCB : measure_measurable (mu T hT) (~` B).
  exact: measure_measurable_complement hB.
have hA2 : measure_measurable nu (~` B).
  exact: (@current_measurable_restriction_set_measurable R h2 n m Full hFull
    T hT A hA hS (~` B) hCB).
have hPair := @current_measurable_restriction_complement_pair R h2 n m Full
  hFull (restr T hT A hA) hS B (~` B) hA1 hA2
  (fun x => conj (fun h hn => hn h) (@contrapT _)).
have hSet : A `&` B = B.
  by apply/seteqP; split=> x; [case|move=> hx; split=> //; exact: hBA].
have hI1 : measure_measurable (mu T hT) (A `&` B) by rewrite hSet.
have hE1 := @current_measurable_restriction_intersection R h2 n m Full hFull
  T hT A hA hS B hB hA1 hI1.
have hE2 := @current_measurable_restriction_intersection R h2 n m Full hFull
  T hT A hA hS (~` B) hCB hA2 hD.
have hE3 := @current_measurable_restriction_set_congruence R h2 n m Full hFull
  T hT _ _ hI1 hB hSet.
rewrite {1}hPair hE1 hE2 hE3.
by rewrite addrC addKr.
Qed.
End AdmissibleDeformationIndependenceRestriction.

Section AdmissibleDeformationIndependenceImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY :=
  (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation C := (fun p => @current_space R h2 n Full hFull p).
Local Notation spt := (fun p (P : C p) =>
  @current_support R h2 n Full hFull p P).
Variables u w : X -> R.
Hypothesis hu : is_admissible_weight u.
Hypothesis hw : is_admissible_weight w.
Local Notation Wu := (admissible_domain u).
Local Notation Ww := (admissible_domain w).
Local Notation hWu := (@admissible_domain_interior R n u hu).
Local Notation hWw := (@admissible_domain_interior R n w hw).
Hypothesis hWU : forall x, Ww x -> Wu x.
Variable f : X -> Y.
Hypothesis hfu : is_admissible_function u f.
Hypothesis hfw : is_admissible_function w f.

(** Source for [admissible_image_smaller_domain]: if {w > 0} is
    contained in {u > 0} and f is u and w admissible, then the images
    f#P computed from {u > 0} and from {w > 0} agree for flat P with
    spt P in {w > 0}; restriction of the source to a neighbourhood of
    spt P leaves f#P unchanged, Federer 4.1.14, p. 371, used in 4.2.2,
    p. 398. *)
Lemma admissible_image_smaller_domain p (P : C p)
    (hP : @is_flat_current R h2 n p Full hFull P) (hS : spt p P `<=` Ww) :
  @admissible_image R h2 n k u hu f hfu p P =
    @admissible_image R h2 n k w hw f hfw p P.
Proof.
have hSu : spt p P `<=` Wu by move=> x /hS; exact: hWU.
rewrite (admissible_image_flat_value hu hfu hP hSu).
rewrite (admissible_image_flat_value hw hfw hP hS).
pose Su := @current_open_restriction R h2 n p Wu Full hWu hFull
  (fun (x : X) (_ : Wu x) => I) P.
have hSpt : @current_support R h2 n Wu hWu p Su `<=` Ww.
  rewrite /Su current_open_restriction_support.
  by move=> x [_ hx]; exact: hS.
have hTrans := @current_open_restriction_transitive R h2 n p Ww Wu Full hWw
  hWu hFull hWU (fun (x : X) (_ : Wu x) => I) (fun (x : X) (_ : Ww x) => I) P.
have hSw := admissible_restriction_flat hw hP hS.
have hRflat : @is_flat_current R h2 n p Ww hWw
    (@current_open_restriction R h2 n p Ww Wu hWw hWu hWU Su).
  by rewrite /Su hTrans.
apply: eq_trans (@current_flat_lipschitz_pushforward_open_restriction R h2 n
  k p Wu Ww FullY hWu hWw hFullY hWU f
  (fun (x : X) (_ : Wu x) => (I : FullY (f x)))
  (admissible_function_local hfu) Su (admissible_restriction_flat hu hP hSu)
  hSpt hRflat) _.
have hCong : forall (hL1 hL2 : @is_locally_metric_lipschitz R XT YT Ww f)
    (S1 S2 : @current_space R h2 n Ww hWw p)
    (hS1 : @is_flat_current R h2 n p Ww hWw S1)
    (hS2 : @is_flat_current R h2 n p Ww hWw S2), S1 = S2 ->
    @CurrentFlatLipschitzPushforward.value R h2 n k p Ww FullY hWw hFullY f
      (fun (x : X) (_ : Ww x) => (I : FullY (f x))) hL1 S1 hS1 =
    @CurrentFlatLipschitzPushforward.value R h2 n k p Ww FullY hWw hFullY f
      (fun (x : X) (_ : Ww x) => (I : FullY (f x))) hL2 S2 hS2.
  move=> hL1 hL2 S1 S2 hS1 hS2 hE; rewrite (Prop_irrelevance hL1 hL2).
  exact: current_flat_lipschitz_pushforward_congruence.
by apply: hCong; exact: hTrans.
Qed.
End AdmissibleDeformationIndependenceImage.

Section AdmissibleDeformationIndependenceSmaller.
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
Variable f : X -> Y.
Hypothesis hfu : is_admissible_function u f.
Hypothesis hfw : is_admissible_function w f.
Variable m : nat.
Variable T : C m.
Hypothesis hTu : is_admissible_degree_current u T.
Hypothesis hTw : is_admissible_degree_current w T.
Local Notation hT := hTu.1.1.1.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m Full hFull T hT).
Local Notation weight := (real_total_integrand
  (fun z : UT => admissible_weight_power u m (set_val z))).
Local Notation psi := (measure_with_density mu weight).
Local Notation Uu r := (@current_slice_strict_superlevel R n Full u r).
Local Notation Uw r := (@current_slice_strict_superlevel R n Full w r).
Local Notation hUu r := (@current_slice_strict_superlevel_measurable R h2 n Full
  hFull u (@admissible_weight_continuous R n u hu) m T hT r).
Local Notation hUw r := (@current_slice_strict_superlevel_measurable R h2 n Full
  hFull w (@admissible_weight_continuous R n w hw) m T hT r).
Local Notation Gu r := (@admissible_image R h2 n k u hu f hfu m
  (@current_measurable_restriction R h2 n m Full hFull T hTu.1.1.1 (Uu r)
    (@current_slice_strict_superlevel_measurable R h2 n Full hFull u
      (@admissible_weight_continuous R n u hu) m T hTu.1.1.1 r))).
Local Notation Gw r := (@admissible_image R h2 n k w hw f hfw m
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
exists (admissible_weight_power u m (set_val z))%:E.
split; first exact/real_total_integrand_graph.
by rewrite lee_fin /admissible_weight_power exprn_ge0 // invr_ge0 hu.1.
Qed.

(** Source for [admissible_smaller_weight_density_small]: for w <= u,
    the integral of u^-m d||T|| over {u > r} cap {w <= r} tends to 0 as
    r -> 0+, by 2.1.3(5), p. 54, since these sets decrease to a subset
    of {w = 0} and ||T||{w = 0} = 0; Federer 4.2.2, p. 398. *)
Lemma admissible_smaller_weight_density_small (e : R) : 0 < e ->
  exists d : R, 0 < d /\ forall r : R, 0 < r -> r < d ->
    (psi (Uu r `&` ~` Uw r) <= e%:E)%E.
Proof.
move=> he.
have hpm := admissible_density_measure hu hTu.
pose t (j : nat) : R := j.+1%:R^-1.
pose F (j : nat) := Uu 0 `&` ~` Uw (t j).
have hFm j : measure_measurable psi (F j).
  apply: (measure_with_density_measurable hm hWeightPos).
  apply: (measure_measurable_intersection hm (hUu 0)).
  exact: measure_measurable_complement (hUw (t j)).
have hFdec i j : (i <= j)%N -> F j `<=` F i.
  move=> hij z [h0 hz]; split=> // hzi; apply: hz.
  apply: le_lt_trans _ hzi.
  by rewrite /t lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
have hF0 : (psi (F 0%N) < +oo)%E.
  exact: le_lt_trans (measure_mono hpm (@subsetT _ (F 0%N)))
    (admissible_density_total hTu).2.
have [_ [_ hLim]] := measure_continuity_above hpm hFm hFdec hF0.
have hcap : \bigcap_j F j `<=` [set z : UT | w (set_val z) = 0].
  move=> z hz; apply/eqP; rewrite eq_le hw.1 andbT leNgt; apply/negP=> hpos.
  have [j hj] := real_reciprocal_below hpos.
  by have [_ hj'] := hz j I; apply: hj'.
have hnull : psi (\bigcap_j F j) = 0%E.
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

(** Source for [admissible_smaller_weight_image_difference]: for
    w <= u and r > 0, f#(T restricted to {u > r}) minus
    f#(T restricted to {w > r}) has mass at most the integral of
    u^-m d||T|| over {u > r} cap {w <= r}, by the estimate of Federer
    4.2.2, p. 397, used for the case u <= v on p. 398. *)
Lemma admissible_smaller_weight_image_difference r : 0 < r ->
  (MY m (Gu r - Gw r)%R <= psi (Uu r `&` ~` Uw r))%E.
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
rewrite hEw -(admissible_image_smaller_domain hu hw hWU hfu hfw hFlatB hSptB).
rewrite -(admissible_image_sub hfu (admissible_superlevel_image_flat hu hTu hr)
  (admissible_restriction_flat hu hFlatB hSptBu)).
have hBA : Uw r `<=` Uu r.
  by move=> z hz; apply: lt_le_trans hz (hwu _).
have hD : measure_measurable mu (Uu r `&` ~` Uw r).
  apply: (measure_measurable_intersection hm (hUu r)).
  exact: measure_measurable_complement (hUw r).
rewrite /TB (admissible_restriction_nested_difference (hUu r) (hUw r) hBA hD).
exact: (admissible_restriction_image_mass hu hfu (hAd:=hTu) hD hr
  (@subIsetl _ _ _)).
Qed.

(** Source for [admissible_degree_pushforward_smaller_weight]: if
    w <= u and f, T are both u and w admissible, then
    f_{#u}T = f_{#w}T, the special case of the last assertion of
    Federer 4.2.2, p. 398. *)
Theorem admissible_degree_pushforward_smaller_weight :
  admissible_degree_pushforward hu hfu hTu =
    admissible_degree_pushforward hw hfw hTw.
Proof.
have [hLw _ _] := admissible_degree_pushforward_limit hw hfw hTw.
rewrite {1}/admissible_degree_pushforward.
apply: admissible_limit_eq=> e he.
have he2 : 0 < e / 2 by rewrite divr_gt0 ?ltr0n.
have [d1 [hd1 h1]] := hLw _ he2.
have [d2 [hd2 h2']] := admissible_smaller_weight_density_small he2.
exists (Num.min d1 d2); split; first by rewrite lt_min hd1 hd2.
move=> r hr hrd.
have hrd1 : r < d1 by apply: lt_le_trans hrd _; rewrite ge_min lexx.
have hrd2 : r < d2 by apply: lt_le_trans hrd _; rewrite ge_min lexx orbT.
apply: le_trans (admissible_mass_difference_triangle _ _ (Gw r)) _.
rewrite (admissible_mass_difference_symmetric (Gw r)).
apply: le_trans (leeD (h1 r hr hrd1)
  (le_trans (admissible_smaller_weight_image_difference hr) (h2' r hr hrd2)))
  _.
by rewrite -EFinD lee_fin -splitr.
Qed.
End AdmissibleDeformationIndependenceSmaller.

Section AdmissibleDeformationIndependenceGeneral.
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
Variable f : X -> Y.
Hypothesis hfu : is_admissible_function u f.
Hypothesis hfv : is_admissible_function v f.

(** Source for [admissible_degree_pushforward_independent]: if f and T
    are both u and v admissible, then f_{#u}T = f_{#v}T, Federer 4.2.2,
    p. 398, by the case of comparable weights applied to u, inf{u, v}
    and to v, inf{u, v}. *)
Theorem admissible_degree_pushforward_independent m (T : C m)
    (hTu : is_admissible_degree_current u T)
    (hTv : is_admissible_degree_current v T) :
  admissible_degree_pushforward hu hfu hTu =
    admissible_degree_pushforward hv hfv hTv.
Proof.
have hw := admissible_weight_min_weight hu hv.
have hfw := admissible_function_smaller_weight hw
  (@admissible_weight_min_le_left R n u v) hfu.
have hTw := admissible_degree_current_min hu hv hTu hTv.
rewrite (admissible_degree_pushforward_smaller_weight hu hw
  (@admissible_weight_min_le_left R n u v) hfu hfw hTu hTw).
by rewrite (admissible_degree_pushforward_smaller_weight hv hw
  (@admissible_weight_min_le_right R n u v) hfv hfw hTv hTw).
Qed.

(** Source for [admissible_pushforward_independent]: if f and the
    m dimensional current T are both u and v admissible, then
    f_{#u}T = f_{#v}T, Federer 4.2.2, p. 398. *)
Theorem admissible_pushforward_independent m (T : C m)
    (hTu : is_admissible_current u T) (hTv : is_admissible_current v T) :
  admissible_pushforward hu hfu hTu = admissible_pushforward hv hfv hTv.
Proof. exact: admissible_degree_pushforward_independent. Qed.
End AdmissibleDeformationIndependenceGeneral.
