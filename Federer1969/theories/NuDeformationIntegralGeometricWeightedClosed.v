(** Federer (1969), 4.2.26, pp. 427 and 431. For a bounded
    continuous weight cutoff, weak variation convergence gives the
    upper estimate on a compact portion outside a distance tube. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric RealMetricBackground MetricClosedBalls EuclideanClosedBallCompact
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison MeasureIntegralGraphEquivalence
  MeasureExtendedCharacteristicIntegral
  MeasureDensityUP MeasureDensity RealFiniteDensityIntegral
  PartialFunctionBasic PartialExtendedOrderLoci CharacteristicFunctionUP
  CharacteristicFunctionSealed BorelRegularMeasureUP RadonBorelRegularity
  RadonMeasureUP RadonMeasureBounds TopologicalBorel IsotropyGroupTopology
  SummableRealFunctionUP ContinuousRealIntegrandMeasurable
  ContinuousRadonDensity
  CompactCutoffUP LocalizedCompactCutoffUP LocalizedCompactCutoff
  CompactSupportFunctionUP CompactSupportProducts ExtendedRealOrderLimit
  NuDeformationWeightedConvergenceApprox.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_deformation_integral_geometric_compact_cutoff_bounds]:
    estimate the weighted mass of a compact set between the integrals
    of the cutoff and its surrounding open set in Federer 2.5.14,
    pp. 107--108. *)
Lemma nu_deformation_integral_geometric_compact_cutoff_bounds (R : realType)
    (Y : topologicalType) (eta : set Y -> \bar R) (A V : set Y)
    (phi : Y -> R) v :
  is_measure eta -> is_radon_measure eta -> compact A -> open V ->
  is_localized_compact_cutoff A V phi ->
  is_measure_integral eta (real_total_integrand phi) v ->
  (eta A <= v <= eta V)%E.
Proof.
move=> hm hr hA hV hphi hI.
have hMeasA : measure_measurable eta A.
  apply: (borel_regular_borel_measurable hm (radon_borel_regular hm hr)).
  exact: (closed_borel_set (compact_closed (radon_hausdorff hr) hA)).
have hMeasV := radon_open_measurable hr hV.
pose c B := @CharacteristicFunction.value R Y B.
have hChar B : is_characteristic_function B (c B).
  exact: CharacteristicFunction.laws.
have hIChar B : measure_measurable eta B ->
    is_measure_integral eta (real_total_integrand (c B)) (eta B).
  move=> hB; apply: (measure_integral_graph_equivalent _
    (measure_total_characteristic_integral hm (hChar B) hB)).
  by move=> x a; rewrite real_total_integrand_graph.
have hL := localized_compact_cutoff_laws hphi.
apply/andP; split.
- apply: (measure_integral_monotone hm (hIChar _ hMeasA) hI).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)).
  move=> x _; exists (c A x)%:E, (phi x)%:E.
  rewrite !real_total_integrand_graph lee_fin; split=> //; split=> //.
  case: (pselect (A x))=> hx.
    by rewrite (characteristic_on_set (hChar A) hx)
      (compact_cutoff_on_set hL hx).
  rewrite (characteristic_off_set (hChar A) hx).
  exact: (andP (compact_cutoff_range hL x)).1.
apply: (measure_integral_monotone hm hI (hIChar _ hMeasV)).
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm)).
move=> x _; exists (phi x)%:E, (c V x)%:E.
rewrite !real_total_integrand_graph lee_fin; split=> //; split=> //.
case: (pselect (V x))=> hx.
  rewrite (characteristic_on_set (hChar V) hx).
  exact: (andP (compact_cutoff_range hL x)).2.
rewrite (characteristic_off_set (hChar V) hx).
suff e0 : phi x = 0 by rewrite e0.
apply: contrapT => hn; apply: hx.
apply: (localized_compact_cutoff_support hphi).
exact: subset_closure hn.
Qed.

Section NuGeometricWeightedClosed.
Variable R : realType.
Variable n : nat.
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Variable w : Y -> R.
Hypothesis hW : continuous (w : Y -> real_line_metric R).
Hypothesis hPos : forall x, 0 <= w x.
Local Notation D mu := (measure_with_density mu (real_total_integrand w)).

(** Source for [nu_deformation_integral_geometric_weighted_closed]:
    combine localized compact gauges (Federer 2.5.14, p. 108) with
    weak modular variation convergence (4.2.26, p. 427) on the
    compact exterior portion of the projection estimate on p. 431. *)
Theorem nu_deformation_integral_geometric_weighted_closed
    (rho : nat -> set Y -> \bar R) (mu : set Y -> \bar R) (A : set Y) e :
  (forall i, is_measure (rho i) /\ is_radon_measure (rho i)) ->
  is_measure mu -> is_radon_measure mu ->
  (forall i, is_radon_measure (D (rho i))) -> is_radon_measure (D mu) ->
  nu_deformation_compact_measure_limit rho mu -> compact A -> 0 < e ->
  exists N, forall i, (N <= i)%N -> (D (rho i) A <= D mu A + e%:E)%E.
Proof.
move=> hR hm hr hDR hD hWeak hA he.
have hh := radon_hausdorff hD.
have hl := radon_locally_compact hD.
have dm (nu : set Y -> \bar R) (hn : is_measure nu) : is_measure (D nu).
  apply: (@measure_with_density_is_measure R Y nu hn _).
  exact: (continuous_radon_density_nonnegative hn hPos).
have hLf : D mu A \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative (dm mu hm) _.
  exact: (radon_compact_finite hD hA).
have he2 : 0 < e / 2 by rewrite divr_gt0.
have hUpper : (D mu A < D mu A + (e / 2)%:E)%E.
  rewrite -(fineK hLf) -EFinD lte_fin ltrDl.
  exact: he2.
have [V [hV [hAV hMassV]]] := radon_outer_strict_approximation hD hUpper.
pose phi := @localized_compact_cutoff R Y A V hh hl hA hV hAV.
have hphi := @localized_compact_cutoff_specification R Y A V hh hl hA hV hAV.
have hCompact := compact_cutoff_function (localized_compact_cutoff_laws hphi).
have hProd : compactly_supported_continuous_functions (fun x => phi x * w x).
  have eProd : (fun x => phi x * w x) = (fun x => w x * phi x).
    by apply: funext=> x; rewrite mulrC.
  by rewrite eProd; exact: compact_support_continuous_multiplier hW hCompact.
have [v [b [hVi [hB hLim]]]] := hWeak _ hProd.
have hIntegral (nu : set Y -> \bar R) (hn : is_measure nu)
    (hnR : is_radon_measure nu) z :
  is_measure_integral nu (real_total_integrand (fun x => phi x * w x)) z ->
  is_measure_integral (D nu) (real_total_integrand phi) z.
  move=> hi.
  have hBorel := radon_borel_regular hn hnR.
  have hMeas := continuous_real_integrand_measurable hn hBorel hW.
  have hP := continuous_radon_density_nonnegative hn hPos.
  have hMeasPhi := continuous_real_integrand_measurable hn hBorel hCompact.1.
  apply: (@real_finite_density_integral_iff R Y nu (D nu) hn w phi
    (measure_with_density_laws nu _) hMeas hP hMeasPhi _).2.
  exact: hi.
have /andP [_ hb] := nu_deformation_integral_geometric_compact_cutoff_bounds
  (dm mu hm) hD hA hV hphi (hIntegral mu hm hr _ hB).
have hUp : (b%:E < (b + e / 2)%:E)%E by rewrite lte_fin ltrDl.
have [N hN] := hLim.2 _ hUp.
exists N=> i hi.
have /andP [hv _] := nu_deformation_integral_geometric_compact_cutoff_bounds
  (dm _ (hR i).1) (hDR i) hA hV hphi
  (hIntegral _ (hR i).1 (hR i).2 _ (hVi i)).
apply: le_trans (le_trans hv (ltW (hN i hi))) _.
rewrite EFinD.
apply: le_trans (leeD (le_trans hb (ltW hMassV)) (lexx _)) _.
rewrite -addeA -EFinD.
by have -> : e / 2 + e / 2 = e by rewrite -splitr.
Qed.
End NuGeometricWeightedClosed.

Section NuGeometricClippedWeights.
Variable R : realType.
Variable n : nat.
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Variable v : Y -> R.
Hypothesis hV : continuous (v : Y -> real_line_metric R).
Variable r : R.
Hypothesis hr : 0 < r.

(** Source for [nu_deformation_integral_geometric_clipped_weight]:
    the 4.2.13 inverse-power weight, Federer p. 410, truncated at a
    positive level to test weak variation convergence on p. 427. *)
Definition nu_deformation_integral_geometric_clipped_weight p (x : Y) : R :=
  ((Order.max r (v x))^-1) ^+ p.
Local Notation w p := (nu_deformation_integral_geometric_clipped_weight p).

(** Source for [nu_deformation_integral_geometric_clipped_weight_laws]:
    a clipped inverse power is an everywhere continuous nonnegative
    compact-test multiplier and agrees with the unmodified positive
    cutoff weight of 4.2.2, p. 397, on the cutoff. *)
Lemma nu_deformation_integral_geometric_clipped_weight_laws p :
  continuous (w p : Y -> real_line_metric R) /\
  (forall x, 0 <= w p x) /\
  forall x, r <= v x -> w p x = ((v x)^-1) ^+ p.
Proof.
have hMax x : 0 < Order.max r (v x) by rewrite lt_max hr.
split; last first.
  split.
    move=> x; rewrite /nu_deformation_integral_geometric_clipped_weight.
    by rewrite exprn_ge0 // invr_ge0; exact: ltW (hMax x).
  move=> x hx; rewrite /nu_deformation_integral_geometric_clipped_weight.
  by rewrite max_r.
pose i x := (Order.max r (v x))^-1.
have hConst c : continuous (fun _ : Y => (c : real_line_metric R)).
  exact: cst_continuous.
have hInv : continuous (i : Y -> real_line_metric R).
  move=> x; apply: (@continuousV R Y (fun y => Order.max r (v y)) x).
    by rewrite gt_eqF.
  exact (@continuous_max R Y (fun _ => r) v x (hConst r x) (@hV x)).
change (continuous (fun x : Y => (i x)^+p : real_line_metric R)).
elim: p=> [|p ih].
  have -> : (fun x : Y => (i x)^+0 : real_line_metric R) = fun _ => 1.
    by apply: funext=> x; rewrite expr0.
  exact: cst_continuous.
have -> : (fun x : Y => (i x)^+p.+1 : real_line_metric R) =
    fun x => i x * (i x)^+p by apply: funext=> x; rewrite exprS.
move=> x; exact: (@continuousM R Y i (fun y => (i y)^+p) x (hInv x) (ih x)).
Qed.

(** Source for [nu_deformation_integral_geometric_clipped_weight_radon]:
    the continuous cutoff density over the original weak variations is
    Radon by Federer 2.4.10, p. 85 and 2.2.5, p. 62, as needed in the
    4.2.13 projection estimate for 4.2.26, p. 431. *)
Lemma nu_deformation_integral_geometric_clipped_weight_radon p
    (mu : set Y -> \bar R) :
  is_measure mu -> is_radon_measure mu ->
  is_radon_measure (measure_with_density mu (real_total_integrand (w p))).
Proof.
move=> hm hR.
have [hw [hPos _]] := nu_deformation_integral_geometric_clipped_weight_laws p.
pose C k := metric_closed_ball (0 : Y) k.+1%:R.
pose A k := [set x : Y | mdist (0 : Y) x < k.+1%:R].
have hC k : compact (C k) := @euclidean_closed_metric_ball_compact R n _ _.
have hA k : open (A k) := @metric_open_ball_open R Y _ _.
have hAC k : A k `<=` C k by move=> x hx; exact: ltW hx.
have hCover : setT `<=` \bigcup_k A k.
  move=> x _; have h0 := mdist_ge0 (0 : Y) x.
  exists (Num.bound (mdist (0 : Y) x)) => //.
  by apply: lt_le_trans (archi_boundP h0) _; rewrite ler_nat.
have hCoverC : setT `<=` \bigcup_k C k.
  move=> x hx; have [k _ hk] := hCover x hx.
  by exists k => //; exact: hAC k x hk.
exact: (@continuous_radon_density_radon R Y mu hm hR (w p) hw hPos C A
  hC hA hAC hCoverC hCover).
Qed.
End NuGeometricClippedWeights.
