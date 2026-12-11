(** Giusti (2003), section 10.2, proof of (10.38)–(10.39).
    In the homogeneous comparison, the actual weak Hessian is
    the difference of the original and zero-trace Hessians.
    Identify it with the derivatives of the harmonic map. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormInequalities InnerNormedTopology Hom
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP
  SymmetricForms EllipticSystemForms CurrentMapDifferential
  ClassOneWeakHarmonic EllipticInwardBalls ConstantEllipticHarmonic EllipticHessian EllipticDirectionalDerivative CoveringFamilyUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import InteriorHarmonicWeakHessian BoundaryWeakComparisonSubtraction.
From Federer Require Import EuclideanRankOneInner SymmetricOperatorNorm TotalScalarLpUP
  RealNormUP HilbertFormCompactness MeasureIntegralGraphEquivalence EllipticLegendreSufficiency
  InnerNormedTopology NormDifferentialUP.
From Giusti2003 Require Import InteriorVolumeHessianComparison InteriorDirichletVolumeSolution DirichletGradientAssembly
  InteriorBallHomothety.
From Federer Require Import RestrictedAlmostEverywhere RestrictedFunctionMeasurability MeasureIntegralAlmostEquality FiniteBorelProductRestriction
  RadialHolderExtensionPolar EuclideanRankOneInner FiniteNormMetricPolish.
From Giusti2003 Require Import BoundaryHessianCentredComparison BoundaryHessianDifferenceMoments BoundaryActualTraceErrors.
From Federer Require Import EuclideanBallVolume RealPower RealPowerNaturalHausdorff.
From Giusti2003 Require Import InteriorVolumeHessianOscillation InteriorHessianMomentRestriction
  InteriorHessianCentredMoment InteriorCampanatoDecay.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorVolumeHessianEndpoint.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation U z r := (metric_open_ball z r).
Local Notation hU z r := (@elliptic_euclidean_ball_interior R m z r).
Local Notation mu z r := (measure_restrict Leb (U z r)).
Local Notation hm z r := (measure_restrict_is_measure hLeb (U z r)).
Local Notation I z r g a := (is_measure_integral (mu z r) (real_total_integrand g) a%:E).
Local Notation M z r T f := (is_measure_measurable_function (mu z r) (partial_function_total (f : E -> T))).
Local Notation MY z r f a := (M z r YT f /\ I z r (fun x => (NY (f x))^+2) a).
Local Notation MH z r f a := (M z r HT f /\ I z r (fun x => (NH (f x))^+2) a).
Local Notation D z r f := (@current_map_differential R m k (U z r) f).
Local Notation e := (@coordinate_basis R m).
Local Notation wd z r f i g := (@has_weak_derivative R m (U z r) (hU z r) 1%N
  (gt_one_coordinate_multiindex i) f g).
Local Notation Dw z r f i := (@elliptic_directional_derivative R m k (U z r) (e i) f).
Local Notation NX := (inner_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z)).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation col W := (fun i x => build (fun l j => W i l j x)).
Local Notation transpose W := (fun i l => W l i).
Local Notation sq G := (fun x => \sum_(i < m) (NH (G i x))^+2).
Local Notation column f := (fun x => (NH (f x))^+2).
Local Notation shift P L := (fun i x => P i x-L i).
Variable A : S_m H R^o 2.
Variables c M0 : R.
Hypotheses (hc : 0 < c) (hM0 : 0 <= M0) (hA : (op A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A).

Local Notation mass s := (euclidean_unit_ball_volume R m*s^+m).
Local Notation pow s := (real_power s m%:R).

Theorem giusti_10_39_interior_volume_hessian_endpoint :
  exists K, 0 <= K /\ forall (z : E) outer,
    0 < outer ->
    forall (u g : X -> Y) (F : X -> H) (W : 'I_m -> 'I_m -> 'I_k -> X -> R) B G,
    0 <= B -> 0 <= G ->
    let P := col (transpose W) in
    (forall s, 0 < s -> s <= outer ->
      exists a0 b0 g0 b,
        MY z s u a0 /\ MH z s F b0 /\ MY z s g g0 /\ g0 <= G*pow s /\
        (forall i j, wd z s (fun x => u x j) i (fun x => F x (e i) j)) /\
        (forall i l j, wd z s (fun x => F x (e l) j) i (W i l j)) /\
        (forall phi, is_elliptic_system_test (U z s) phi -> exists v : R,
          I z s (fun x => a (F x) (D z s phi x)) v /\ I z s (fun x => dotY (g x) (phi x)) v) /\
        (forall i, M z s HT (P i)) /\ I z s (sq P) b) ->
    (exists L b, I z outer (sq (shift P L)) b /\ b <= B*pow outer) ->
    forall s, 0 < s -> s <= outer ->
      exists L b, I z s (sq (shift P L)) b /\ b <= K*(B+G)*pow s.
Proof.
have [C [hC hOsc]] := @giusti_10_39_interior_volume_hessian_oscillation R n k A c M0 hc hM0 hA hRank.
have hm0 : 0 < (m%:R : R) by rewrite ltr0n.
have [K [hK hRate]] := @giusti_10_39_interior_campanato_decay R C m%:R hC hm0.
exists K; split; first exact hK.
move=> z outer hOut u g F W B G hB hG P hData [Lc [bc [hIc hBc]]].
pose radius s := if 0 < s then Order.min s outer else outer.
have hPosR s : 0 < radius s.
  rewrite /radius; case: (ltP 0 s)=> // hs.
  by rewrite lt_min hs hOut.
have hCapR s : radius s <= outer.
  by rewrite /radius; case: (0<s)=> //; rewrite ge_min lexx orbT.
have eR s (hs : 0 < s) (hS : s <= outer) : radius s=s.
  by rewrite /radius hs (min_idPl hS).
have hExist s : exists p : ('I_m -> H)*R,
    I z (radius s) (sq (shift P p.1)) p.2 /\ 0 <= p.2 /\
    forall L a0, I z (radius s) (sq (shift P L)) a0 -> p.2 <= a0.
  have h := @hData (radius s) (hPosR s) (hCapR s).
  destruct h as (_ & _ & _ & b & _ & _ & _ & _ & _ & _ & _ & hP & hP2).
  have hMass0 : 0 < mass (radius s).
    exact: mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 _ (hPosR s)).
  have hME : mu z (radius s) setT = (mass (radius s))%:E.
    by rewrite /measure_restrict setIT; exact: elliptic_open_ball_measure (hPosR s).
  have [L [b0 h0]] := @giusti_10_39_centred_hessian_moment_minimizer R E m k
    (mu z (radius s)) (hm z (radius s)) P (mass (radius s)) hMass0 hME hP b hP2.
  by exists (L,b0).
have [best hBest] := choice hExist.
pose phi s := (best s).2.
have hPos s (_ : 0 < s) : 0 <= phi s := (hBest s).2.1.
have hM s t (ht : 0 < t) (htr : t <= s) : phi t <= phi s.
  have hs := lt_le_trans ht htr.
  have hSubR : radius t <= radius s.
    rewrite /radius ht hs le_min.
    apply/andP; split; first by rewrite ge_min htr.
    by rewrite ge_min lexx orbT.
  have hSub : U z (radius t) `<=` U z (radius s) by move=> x hx; exact: lt_le_trans hx hSubR.
  have h := @hData (radius s) (hPosR s) (hCapR s).
  destruct h as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & hP & _).
  have hPM i := @giusti_10_39_shifted_column_measurable R E m k
    (mu z (radius s)) (hm z (radius s)) (P i) ((best s).1 i) (hP i).
  have [q [_ [hq hQ]]] := @giusti_10_38_hessian_moment_restrict R E m k Leb hLeb
    (U z (radius s)) (U z (radius t)) hSub (@elliptic_open_ball_measurable R m z (radius t))
    (shift P (best s).1) (phi s) hPM (hBest s).1.
  exact: le_trans ((hBest t).2.2 _ _ hq) hQ.
have hStep s t (ht : 0 < t) (htr : t <= s) (hsO : s <= outer) :
    phi t <= C*(real_power (t/s) (m%:R+2)*phi s+G*pow s).
  have hs := lt_le_trans ht htr.
  have hto := le_trans htr hsO.
  have eS := @eR s hs hsO.
  have eT := @eR t ht hto.
  have [a0 [b0 [g0 [b [hu [hF [hg [hg0 [hDu [hD2 [hWeak [hP hP2]]]]]]]]]]]] := @hData s hs hsO.
  have hI := (hBest s).1.
  rewrite eS in hI.
  have [L [q [hq hQ]]] := @hOsc z s t hs ht htr u g F W a0 b0 g0
    hu hF hg hDu hD2 hWeak hP (best s).1 (phi s) hI.
  have hQ' : I z (radius t) (sq (shift P L)) q by rewrite eT.
  apply: le_trans ((hBest t).2.2 L q hQ') _.
  apply: le_trans hQ _.
  have eP : real_power (t/s) (m%:R+2)=(t/s)^+m.+2.
    rewrite -natrD addn2.
    exact: (@real_power_natural_exponent R (t/s) m.+2 (divr_ge0 (ltW ht) (ltW hs))).
  rewrite eP.
  exact: (@ler_wpM2l R _ hC _ _ (lerD (lexx _) hg0)).
have hIc0 : I z (radius outer) (sq (shift P Lc)) bc by rewrite (@eR outer hOut (lexx _)).
have hStart := le_trans ((hBest outer).2.2 Lc bc hIc0) hBc.
move=> t ht htO.
exists (best t).1,(phi t); split.
- have h := (hBest t).1.
  by rewrite (@eR t ht htO) in h.
exact: (@hRate phi outer B G hOut hB hG hPos hM hStep hStart t ht htO).
Qed.
End InteriorVolumeHessianEndpoint.
