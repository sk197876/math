(** Giusti (2003), section 10.3, the regular-boundary argument.
    The two quadratic bounds on the flattened volume load
    depend uniformly on the outer gradient and the original
    volume load. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanLebesgueDimensions FiniteCoordinates InnerProductUP InnerMetric InnerNorm InnerNormInequalities
  Hom RealNormUP HilbertFormCompactness VectorDaniellHypotheses FiniteNormMetricPolish HomCompositionDeterminant
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionBasic MeasurableFunctionUP MeasurableTotalBasic SummableRealFunctionUP
  LatticeL1ApproximationLaws RadialHolderExtensionPolar
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms CurrentMapDifferential
  Bilinear RealMetricBackground BorelFunctionBasic BorelFunctionUP RealPower RealPowerExponentOrder.
From Giusti2003 Require Import BoundaryHalfCube BoundarySquareRestriction BoundaryActualTraceErrors
  BoundaryMatchingTraceSubtraction BoundaryGradientMorrey BoundaryGradientCampanato
  BoundaryCampanatoMeanMonotonicity DirichletGradientAssembly.
From Giusti2003 Require Import BoundaryVolumeGradientEndpoint BoundaryChartVolumeDataRates.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryUniformChartVolumeRates.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation e := (@coordinate_basis R m).
Local Notation Form := (S_m H R^o 2).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z)).
Local Notation RT := (real_line_metric R).
Local Notation a := (@elliptic_form_value R H).
Variables (A : X -> Form) (A0 : Form).
Variables (outer L c M0 eta : R) (omega : R -> R).
Hypotheses (hOuter : 0 < outer) (hOuter1 : outer <= 1) (hL : 0 <= L)
  (hB : forall p q, is_borel_function (fun x : E => (a (A x) p q : RT)))
  (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= a A0 (rank v w) (rank v w))
  (hM0 : 0 < M0) (hEta : 0 < eta) (hEta1 : eta < 1)
  (hA0 : (op A0 <= M0%:E)%E).
Hypotheses (hOmega : forall s, 0 < s -> s < outer -> 0 <= omega s <= L*real_power s 1)
  (hFreeze : forall s, 0 < s -> s < outer -> forall x, Q s x -> (op (A0-A x)%R <= (omega s)%:E)%E)
  (hMod : forall eps, 0 < eps -> exists r, 0 < r /\
    forall s, 0 < s -> s < r -> (omega s)^+2 <= eps).
Variables (P : X -> Hom H Y) (C0 L0 : R).
Hypotheses (hC0 : 0 <= C0) (hL0 : 0 <= L0)
  (hP0 : forall w, NY (P 0 w) <= C0*NH w)
  (hP : forall s, 0 < s -> s < outer -> forall x, Q s x -> forall w : H,
    NY (P x w-P 0 w) <= (L0*s)*NH w).
Local Notation v g F x := (g x+P x (F x)).
Local Notation pow s := (real_power s m%:R).

Theorem giusti_10_13_uniform_chart_volume_rates beta :
  0 < beta -> beta < m%:R -> m%:R <= beta+2 ->
  exists B0 S0, 0 <= B0 /\ 0 <= S0 /\
    forall (u g : X -> Y) (F : X -> H) b0 A1,
      @giusti_10_32_flat_trace R n k u F -> MH (Q outer) F b0 -> 0 <= A1 ->
      (forall s, 0 < s -> s < outer -> forall phi, is_elliptic_system_test (Q s) phi -> exists d : R,
        I half (fun x => a (A x) (F x) (D phi x)) d /\ I half (fun x => dotY (g x) (phi x)) d) ->
      (forall s, 0 < s -> s < outer -> exists q, MY (Q s) g q /\ q <= A1*pow s) ->
      M (Q outer) YT (fun x => v g F x) ->
      (forall s, 0 < s -> s < outer -> exists q,
        MY (Q s) (fun x => v g F x) q /\ q <= B0*(b0+A1)*real_power s beta) /\
      forall s, 0 < s -> s < outer -> exists c1 q,
        MY (Q s) (fun x => v g F x-c1) q /\ q <= S0*(b0+A1)*pow s.
Proof.
move=> hb hbM hbM2.
have [K [hK hRaw]] := @giusti_10_13_volume_gradient_raw_endpoint R n k A A0 outer L c M0 eta omega
  hOuter hOuter1 hB hc hRank hM0 hEta hEta1 hA0 hOmega hFreeze hMod beta hb hbM.
have [J [hJ hCentre]] := @giusti_10_13_volume_gradient_centred_endpoint R n k A A0 outer L c M0 eta omega
  hOuter hOuter1 hL hB hc hRank hM0 hEta hEta1 hA0 hOmega hFreeze hMod.
pose C j := 3*(1+C0^+2*j+L0^+2*K).
have hCap j (hj : 0 <= j) : 0 <= C j.
  exact: mulr_ge0 (ler0n R 3)
    (addr_ge0 (addr_ge0 ler01 (mulr_ge0 (sqr_ge0 _) hj)) (mulr_ge0 (sqr_ge0 _) hK)).
exists (C K),(C J); split; first exact (hCap K hK).
split; first exact (hCap J hJ).
move=> u g F b0 A1 hTrace hF hA1 hW hg hV.
have hb0 := @total_integral_nonnegative R E (mu (Q outer)) _ _ (hm (Q outer))
  (fun x => sqr_ge0 (NH (F x))) hF.2.
rewrite lee_fin in hb0.
pose d := b0+A1.
have hd : 0 <= d := addr_ge0 hb0 hA1.
have hA1d : A1 <= d by rewrite /d lerDr.
have hK0 : 0 <= K*d := mulr_ge0 hK hd.
have hJ0 : 0 <= J*d := mulr_ge0 hJ hd.
have hG s hs hS := @hRaw u g F b0 A1 hTrace hF hA1 hW hg s hs (ltW hS).
have hD s hs hS := @hCentre u g F b0 A1 hTrace hF hA1 hW hg s hs (ltW hS).
have hP' s hs hS x hx := @hP s hs hS x hx (F x).
have h0 := @giusti_10_13_chart_volume_rates R n k outer beta hOuter1 hb hbM hbM2
  g F P C0 L0 A1 (K*d) (J*d) hC0 hL0 hA1 hK0 hJ0 hP0 hP' hV hg hG hD.
move: h0=> [hR0 [hS0 [hR hS]]].
have hD0 j : 3*(A1+C0^+2*(j*d)+L0^+2*(K*d)) <= C j*d.
  have e : C j*d = 3*(d+C0^+2*(j*d)+L0^+2*(K*d)) by rewrite /C; ring.
  rewrite e; apply: (@ler_wpM2l R _ (ler0n R 3)).
  exact: lerD (lerD hA1d (lexx _)) (lexx _).
split.
- move=> s hs hS0'.
  have [q [hq hQ]] := @hR s hs hS0'.
  exists q; split; first exact hq.
  exact: le_trans hQ (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ (hD0 K)).
move=> s hs hS0'.
have [c1 [q [hq hQ]]] := @hS s hs hS0'.
exists c1,q; split; first exact hq.
exact: le_trans hQ (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ (hD0 J)).
Qed.
End BoundaryUniformChartVolumeRates.
