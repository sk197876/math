(** Menne (2013), Lemma 3.6, p. 725. Apply Simon's
    absorption lemma to the weak Hessian after affine subtraction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions EuclideanBallVolume
  RealNormUP HilbertFormCompactness MetricClosedBalls CoveringFamilyUP FiniteCoordinates
  MeasureUP MeasureRestriction MeasureIntegralUP FunctionLatticeSeminormUP
  AdmissibleDeformationRectifiableRestriction RestrictedApproximateTangent
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  ConjugateExponents RealPower RadialHolderExtensionPolar.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification MollificationLpRestriction SobolevGradientLength.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction.
From Menne2013 Require Import InteriorGradientMeasure.
From Federer Require Import Hom EuclideanHomInnerCharts EuclideanCoordinateMetric
  GradientKernelConvolution InnerNormedTopology VectorDaniellPairingMeasurability.
From GT2001 Require Import SobolevLonePassage.
From Menne2013 Require Import NonnegativeMomentRestriction InteriorGradientInterpolation
  InteriorCoordinateLpSum InteriorVectorGradientInterpolation
  InteriorInterpolationParameters InteriorInterpolationPackedEstimate InteriorHessianAbsorption.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorAffineAbsorption.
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
Local Notation gamma p := (1-m%:R/p).
Local Notation sigma p := (m%:R+gamma p).
Local Notation kappa p := (m%:R+gamma p+1).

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


Theorem menne_3_6_interior_affine_absorption p Gamma0 :
  (0 < m)%N -> m%:R < p -> 0 < Gamma0 ->
  exists Gamma : R, 0 < Gamma /\
  forall (a : T) r (v : X -> Y) (F : X -> H) (w : 'I_m -> 'I_k -> 'I_m -> X -> R) A1 B1,
    0 < r ->
    (forall j, L (B a r) (2:R) (fun x => v x j)) ->
    (forall i j, L (B a r) (2:R) (fun x => F x (ex i) j) /\
      Wk a r i (fun x => v x j) (fun x => F x (ex i) j)) ->
    (forall i j e, L (B a r) p (w i j e) /\
      Wk a r e (fun x => F x (ex i) j) (w i j e)) ->
    I (B a r) (fun x => NY (v x)) A1 -> I (B a r) (fun x => NH (F x)) B1 ->
    (forall b s, 0 < s <= r -> B b s `<=` B a r ->
      N (B b (s/4)) p (HessLen w) <=
        Gamma0*real_power s (-sigma p)*N (B b (s/2)) (1:R) (fun x => NH (F x))) ->
    N (B a (r/2)) p (HessLen w) <= Gamma*real_power r (-kappa p)*A1.
Proof.
move=> hm0 hmP hG0.
have hp : 1 < p by apply: le_lt_trans _ hmP; rewrite ler1n; exact hm0.
have hp0 := lt_trans ltr01 hp.
have hg : 0 < gamma p by rewrite subr_gt0 ltr_pdivrMr ?mul1r.
have hk : 0 < kappa p.
  have hm : (0:R) <= m%:R := ler0n R m.
  lra.
have [eps [G1 [he [hG1 hAbs]]]] :=
  @menne_3_6_hessian_absorption R m p (kappa p) (ltW hp) hk.
pose AA := (#|JJ|%:R : R)*A p.
pose BB := (#|JJ|%:R : R)*C.
have hA : 0 <= AA.
  by apply: mulr_ge0 (ler0n R _) _; apply: mulr_ge0; [apply: mulr_ge0; [apply: addr_ge0|]|];
    try exact: ler01; try exact: exprn_ge0 _ (ler0n R 2); exact: real_power_nonnegative.
have hB0 : 0 <= BB by rewrite /BB !mulr_ge0 ?ler0n ?exprn_ge0 ?ler0n.
have hcoef : 0 <= Gamma0*(4:R)^+m*AA :=
  mulr_ge0 (mulr_ge0 (ltW hG0) (exprn_ge0 _ (ler0n R 4))) hA.
have [eta [/andP [heta heta1] hSmall]] := @menne_3_6_interpolation_absorption_parameter R
  (gamma p) (Gamma0*(4:R)^+m*AA) eps hg hcoef he.
pose error := Gamma0*(4/eta)^+m*(BB/eta).
have hEr : 0 <= error := mulr_ge0
  (mulr_ge0 (ltW hG0) (exprn_ge0 _ (divr_ge0 (ler0n R 4) (ltW heta))))
  (divr_ge0 hB0 (ltW heta)).
exists (G1*(1+error)); split.
- have hE0 : 0 < 1+error by lra.
  exact (mulr_gt0 hG1 hE0).
move=> a r v F w A1 B1 hr hv hF hW hvI hFI hRaw.
pose U := B a r.
pose E := error*A1.
have hA1 : 0 <= A1.
  have h := @total_integral_nonnegative R T (mu U) _ _ (hm U)
    (fun x => inner_norm_nonnegative hY (v x)) hvI.
  by move: h; rewrite lee_fin.
have hE : 0 <= E := mulr_ge0 hEr hA1.
have [hHess _] := @menne_3_6_interior_coordinate_abs_sum R T JJJ (mu U) (hm U) p
  (fun j => w j.1.1 j.1.2 j.2) (ltW hp) (fun j => (hW j.1.1 j.1.2 j.2).1).
have hPos x : 0 <= HessLen w x by apply: sumr_ge0=> i _; exact: normr_ge0.
have hDelta : 0 <= Gamma0*(4:R)^+m*AA*real_power eta (gamma p) <= eps.
  by apply/andP; split; [exact: mulr_ge0 hcoef (real_power_nonnegative _ _)|exact hSmall].
apply: le_trans (@hAbs a r (HessLen w) _ E hr hDelta hE hHess hPos _) _.
- move=> b s hs hSub.
  have hs0 := (andP hs).1.
  pose V := B b s.
  have hMeas := @gt_ball_lebesgue_measurable R m b s.
  have hMV := @measure_restrict_measurable R T Leb U V hMeas.
  have eMu : measure_restrict (mu U) V=mu V by rewrite measure_restrict_intersection setIidr.
  have hLP t f : 1 <= t -> L U t f -> L V t f.
    move=> ht hL.
    have [h _] := @gt_7_2_restriction_lp_bound R T (mu U) (hm U) t ht V hMV f hL.
    by rewrite eMu in h.
  have hWR i f g : Wk a r i f g -> Wk b s i f g.
    exact: (@giusti_10_3_weak_derivative_restrict R m V U (hB b s) (hB a r) hSub
      1%N (gt_one_coordinate_multiindex i) f g).
  have [v0 [hv0 hvB]] := @menne_3_6_nonnegative_moment_restrict R T (mu U) (hm U) V
    (fun x => NY (v x)) A1 hMV (fun x => inner_norm_nonnegative hY (v x)) hvI.
  have [f0 [hf0 _]] := @menne_3_6_nonnegative_moment_restrict R T (mu U) (hm U) V
    (fun x => NH (F x)) B1 hMV (fun x => inner_norm_nonnegative hH (F x)) hFI.
  rewrite eMu in hv0 hf0.
  have hT : 0 < eta*s := mulr_gt0 heta hs0.
  have hTs : eta*s < s/4.
    have e : s/4=(1/4:R)*s by ring.
    by rewrite e (ltr_pM2r hs0).
  have [J [hPack hEst]] := @menne_3_6_interior_vector_gradient_interpolation R m k p b s (eta*s)
    hm0 hmP hs0 hT hTs.
  have hVL j := hLP 2 _ (ler1n R 2) (hv j).
  have hFV i j := conj (hLP 2 _ (ler1n R 2) (hF i j).1) (hWR i _ _ (hF i j).2).
  have hWV i j e0 := conj (hLP p _ (ltW hp) (hW i j e0).1) (hWR e0 _ _ (hW i j e0).2).
  have hGrad := @hEst v F w v0 f0 hVL hFV hWV hv0 hf0.
  have hD : 0 <= N V p (HessLen w).
    have hL := hLP p _ (ltW hp) hHess.
    exact: (@function_seminorm_nonnegative R T _ _
      (@finite_total_scalar_lp_norm_laws R T (mu V) (hm V) p%:E) _ hL).
  have hGrad' : N (B b (s/2)) (1:R) (fun x => NH (F x)) <= (#|J|%:R : R)*
      (AA*real_power (eta*s) (sigma p)*N V p (HessLen w)+BB/(eta*s)*A1).
    apply: le_trans hGrad _.
    have eA : m%:R+1-m%:R/p = sigma p by ring.
    have e : (#|J|%:R : R)*#|JJ|%:R*
      (A p*real_power (eta*s) (sigma p)*N V p (HessLen w)+C/(eta*s)*v0) =
      #|J|%:R*(AA*real_power (eta*s) (sigma p)*N V p (HessLen w)+BB/(eta*s)*v0)
      by rewrite /AA /BB; ring.
    rewrite eA e.
    exact (ler_wpM2l (ler0n R _) (lerD (lexx _) (ler_wpM2l (divr_ge0 hB0 (ltW hT)) hvB))).
  have h0 := hRaw b s hs hSub.
  have hSum : N (B b (s/2)) (1:R) (fun x => NH (F x)) <=
      \sum_(j : J) (AA*real_power (eta*s) (sigma p)*N V p (HessLen w)+BB/(eta*s)*A1).
    rewrite sumr_const cardT -cardE.
    have e := mulr_natl (AA*real_power (eta*s) (sigma p)*N V p (HessLen w)+BB/(eta*s)*A1) #|J|.
    by rewrite -e.
  have hPacked := @menne_3_6_interpolation_packed_estimate R m (gamma p) J s eta AA BB Gamma0
    (N V p (HessLen w)) A1 (N (B b (s/2)) (1:R) (fun x => NH (F x)))
    (N (B b (s/4)) p (HessLen w))
    (fun _ => AA*real_power (eta*s) (sigma p)*N V p (HessLen w)+BB/(eta*s)*A1)
    hs0 heta hA hB0 (ltW hG0) hD hA1 hPack (fun _ => lexx _) hSum h0.
  exact hPacked.
have hError : error <= 1+error by lra.
have hK0 := real_power_nonnegative r (-kappa p).
have h := ler_wpM2r hA1 (ler_wpM2r hK0 (ler_wpM2l (ltW hG1) hError)).
rewrite /E.
have e : G1*real_power r (-kappa p)*(error*A1)=G1*error*real_power r (-kappa p)*A1 by ring.
by rewrite e.
Qed.
End InteriorAffineAbsorption.
