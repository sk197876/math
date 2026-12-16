(** Menne (2013), Lemma 3.6, p. 725. Estimate the first
    gradient on the half-ball by summing the scalar interpolation bounds. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions EuclideanBallVolume
  RealNormUP HilbertFormCompactness MetricClosedBalls CoveringFamilyUP FiniteCoordinates
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralComparison
  AdmissibleDeformationRectifiableRestriction RestrictedApproximateTangent
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  ConjugateExponents RealPower RadialHolderExtensionPolar.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification MollificationLpRestriction SobolevGradientLength.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction.
From Menne2013 Require Import InteriorGradientMeasure.
From Federer Require Import Hom EuclideanHomInnerCharts EuclideanCoordinateMetric
  GradientKernelConvolution EuclideanLebesgueHaar InnerNormedTopology VectorDaniellPairingMeasurability RealTotalCharacteristicBounds.
From GT2001 Require Import SobolevLonePassage.
From Menne2013 Require Import NonnegativeMomentRestriction InteriorGradientInterpolation
  InteriorCoordinateLpSum.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorVectorGradientInterpolation.
Variables (R : realType) (m k : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation M W := (measure_measurable Leb W).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W t := (total_scalar_lp (mu W) t%:E).
Local Notation N W t := (finite_total_scalar_lp_norm (mu W) t%:E).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Local Notation Wk a r i := (has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i)).
Local Notation Q p := (finite_conjugate_exponent p).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation A p := ((1+(2:R)^+m)*(2:R)^+m*real_power omega (Q p)^-1).
Local Notation C := (4*(2:R)^+m).
Local Notation sigma p := (m%:R+1-m%:R/p).

Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation ex := (@coordinate_basis R m).
Local Notation JJ := [the finType of ('I_m * 'I_k)%type].
Local Notation JJJ := [the finType of (JJ * 'I_m)%type].
Local Notation HessLen w := (fun x : X => \sum_(j : JJJ) `|w j.1.1 j.1.2 j.2 x|).

Theorem menne_3_6_interior_vector_gradient_interpolation p (a : T) r t :
  (0 < m)%N -> m%:R < p -> 0 < r -> 0 < t -> t < r/4 ->
  exists J : finType,
    (#|J|%:R : R)*(t/4)^+m <= r^+m /\
    forall (u : X -> Y) (F : X -> H) (w : 'I_m -> 'I_k -> 'I_m -> X -> R) A1 B1,
    (forall j, L (B a r) (2:R) (fun x => u x j)) ->
    (forall i j, L (B a r) (2:R) (fun x => F x (ex i) j) /\
      Wk a r i (fun x => u x j) (fun x => F x (ex i) j)) ->
    (forall i j e, L (B a r) p (w i j e) /\
      Wk a r e (fun x => F x (ex i) j) (w i j e)) ->
    I (B a r) (fun x => NY (u x)) A1 -> I (B a r) (fun x => NH (F x)) B1 ->
    N (B a (r/2)) (1:R) (fun x => NH (F x)) <= (#|J|%:R : R)*#|JJ|%:R*
      (A p*real_power t (sigma p)*N (B a r) p (HessLen w)+C/t*A1).
Proof.
move=> hm0 hmP hr ht htr.
have hp : 1 < p by apply: le_lt_trans _ hmP; rewrite ler1n; exact hm0.
have [J [hPack hEst]] := @menne_3_6_interior_gradient_interpolation R m p a r t
  hm0 hmP hr ht htr.
exists J; split; first exact hPack.
move=> u F w A1 B1 hu hF hW huI hFI.
pose U := B a r.
pose V := B a (r/2).
pose entry (j : JJ) (x : X) := F x (ex j.1) j.2.
pose mass := omega*r^+m.
have hMass : mu U setT=mass%:E.
  rewrite /measure_restrict setIT.
  have e : U = [set x : T | `|x-a| < r] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have hM0 : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
have hfMom j : exists b, I U (fun x => `|entry j x|) b.
  have [v [hv _]] := @gt_7_5_finite_mass_lone_bound R T (mu U) (hm U) 2 (ltr1n R 2)
    mass (entry j) hM0 hMass (hF j.1 j.2).1.
  by exists v.
have huMom j : exists b, I U (fun x => `|u x j|) b /\ b <= A1.
  have [v [hv _]] := @gt_7_5_finite_mass_lone_bound R T (mu U) (hm U) 2 (ltr1n R 2)
    mass (fun x => u x j) hM0 hMass (hu j).
  exists v; split; first exact hv.
  have h := @measure_integral_monotone R T (mu U) (hm U) _ _ _ _ hv huI.
  rewrite -lee_fin; apply: h.
  apply: (@real_total_pointwise_order_almost R T (mu U) (hm U)
    (fun x => `|u x j|) (fun x => NY (u x))).
  exact (fun x => @euclidean_coordinate_norm_bound R k j (u x)).
have hHalf : r/2 <= r by lra.
have hF1 j : L V (1:R) (fun x => `|entry j x|).
  have [b hb] := hfMom j.
  have [hL _] := @menne_3_6_nonnegative_integral_lone R T (mu U) (hm U) _ b
    (fun x => normr_ge0 (entry j x)) hb.
  exact: (@gt_ball_lp_restriction R m a 1 (r/2) r _ (lexx _) hHalf hL).1.
have [hSum hBound] := @menne_3_6_interior_coordinate_lp_sum R T JJ (mu V) (hm V) 1
  (fun j x => `|entry j x|) (lexx _) hF1.
have [hL0 _] := @menne_3_6_nonnegative_integral_lone R T (mu U) (hm U) _ B1
  (fun x => inner_norm_nonnegative hH (F x)) hFI.
have hL := (@gt_ball_lp_restriction R m a 1 (r/2) r _ (lexx _) hHalf hL0).1.
have hLen x : NH (F x) <= \sum_j `|entry j x|.
  have e : (\sum_(i < m) \sum_(j < k) `|F x (ex i) j|) = \sum_(j : JJ) `|entry j x|.
    by rewrite /entry pair_bigA.
  rewrite -e.
  exact (@hom_norm_le_entries R m k (F x)).
have hNorm := @finite_total_scalar_lp_norm_order R T (mu V) (hm V) (1:R)%:E _ _ hL hSum.
have hN : N V (1:R) (fun x => NH (F x)) <= \sum_j N V (1:R) (fun x => `|entry j x|).
  apply: le_trans _ hBound.
  apply: hNorm=> x.
  have hSum0 : 0 <= \sum_j `|entry j x| by apply: sumr_ge0=> j _; exact: normr_ge0.
  rewrite (ger0_norm (inner_norm_nonnegative hH (F x))) (ger0_norm hSum0).
  exact (hLen x).
have [hHess _] := @menne_3_6_interior_coordinate_abs_sum R T JJJ (mu U) (hm U) p
  (fun j => w j.1.1 j.1.2 j.2) (ltW hp) (fun j => (hW j.1.1 j.1.2 j.2).1).
pose theta j x := NX ([ffun e => w j.1 j.2 e x] : X).
have hRow j : L U p (theta j).
  apply: (@gt_sobolev_gradient_length_lp R T m (mu U) (hm U) p (ltW hp))=> e.
  have eq : (fun x : T => [ffun e0 => w j.1 j.2 e0 x] e) = w j.1 j.2 e.
    by apply: funext=> x; rewrite ffunE.
  by rewrite eq; exact: (hW j.1 j.2 e).1.
have hRowN j : N U p (theta j) <= N U p (HessLen w).
  apply: (@finite_total_scalar_lp_norm_order R T (mu U) (hm U) p%:E _ _ (hRow j) hHess)=> x.
  have h0 : 0 <= HessLen w x by apply: sumr_ge0=> j0 _; exact: normr_ge0.
  rewrite (ger0_norm (inner_norm_nonnegative hX _)) (ger0_norm h0).
  have hLe : theta j x <= \sum_e `|w j.1 j.2 e x|.
    rewrite /theta -(@inner_norm_topologyE R X _ hX).
    apply: le_trans (euclidean_norm_coordinate_sum _) _.
    by apply: ler_sum=> e _; rewrite ffunE.
  have e : (\sum_(q : JJ) \sum_(e : 'I_m) `|w q.1 q.2 e x|) = HessLen w x.
    by rewrite pair_bigA.
  rewrite -e (bigD1 j) //=.
  apply: le_trans hLe _.
  rewrite lerDl; apply: sumr_ge0=> q _.
  by apply: sumr_ge0=> e0 _; exact: normr_ge0.
have hCoeff : 0 <= A p*real_power t (sigma p).
  by apply: mulr_ge0; [apply: mulr_ge0; [apply: mulr_ge0; [apply: addr_ge0|]|]|];
    try exact: ler01; try exact: exprn_ge0 _ (ler0n R 2); exact: real_power_nonnegative.
have hC : 0 <= C/t by rewrite divr_ge0 ?ltW // mulr_ge0 ?ler0n ?exprn_ge0 ?ler0n.
have hEach j : N V (1:R) (fun x => `|entry j x|) <= (#|J|%:R : R)*
    (A p*real_power t (sigma p)*N U p (HessLen w)+C/t*A1).
  have [v [hv hvB]] := huMom j.2.
  have [b hb] := hfMom j.
  have h := @hEst (fun x => u x j.2) (entry j) (w j.1 j.2) j.1 v b
    (hF j.1 j.2).1 (hF j.1 j.2).2 (hW j.1 j.2) hv hb.
  apply: le_trans h _.
  exact (ler_wpM2l (ler0n R _) (lerD (ler_wpM2l hCoeff (hRowN j)) (ler_wpM2l hC hvB))).
apply: le_trans hN _.
have e : \sum_(j : JJ) ((#|J|%:R : R)*
    (A p*real_power t (sigma p)*N U p (HessLen w)+C/t*A1)) =
    (#|J|%:R : R)*#|JJ|%:R*(A p*real_power t (sigma p)*N U p (HessLen w)+C/t*A1).
  rewrite sumr_const cardT -cardE -mulr_natl; ring.
rewrite -e.
by apply: ler_sum=> j _; exact: hEach.
Qed.
End InteriorVectorGradientInterpolation.
