(** Giusti (2003), section 10.3 and equation (10.57).
    Iterate the interior oscillation inequality for the gradient
    about its mean on smaller concentric balls. *)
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
From Federer Require Import MeasureIntegralUniqueness.
From Giusti2003 Require Import InteriorDivergenceOscillation.
From Giusti2003 Require Import BoundaryGradientMeanComparison BoundarySquareRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorDivergenceEndpoint.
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
Local Notation dotH := (@euclidean_hom_inner_product R m k).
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

Local Lemma giusti_10_57_centred_gradient_moment_minimizer (z : E) r (F : X -> H) b :
  0 < r -> MH z r F b ->
  exists L0 q, I z r (column (fun x => F x-L0)) q /\ 0 <= q /\
    forall L a0, I z r (column (fun x => F x-L)) a0 -> q <= a0.
Proof.
move=> hr [hF hb].
have hMass0 : 0 < mass r := mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 _ hr).
have hMass : mu z r setT=(mass r)%:E.
  by rewrite /measure_restrict setIT; exact: elliptic_open_ball_measure hr.
have hB : I z r (column (fun x => F x-0)) b.
  have e0 : column (fun x => F x-0)=column F by apply: funext=> x; rewrite subr0.
  by rewrite e0.
have [avg [q [hAvg [hQ _]]]] := @giusti_10_27_gradient_mean_comparison
  R m k E (mu z r) (hm z r) F (mass r) b 0 hMass0 hMass hF hB.
exists (build avg),q; split; first exact hQ.
split.
- have h := @total_integral_nonnegative R E (mu z r) _ _ (hm z r) (fun x => sqr_ge0 _) hQ.
  by rewrite lee_fin in h.
move=> L a0 ha.
have [avg' [d [hAvg' [hd hdB]]]] := @giusti_10_27_gradient_mean_comparison
  R m k E (mu z r) (hm z r) F (mass r) a0 L hMass0 hMass hF ha.
have eAvg : avg'=avg.
  apply: funext=> i; apply: funext=> j.
  have h := EFin_inj (measure_integral_unique (hAvg' i j) (hAvg i j)).
  have hmN : mass r != 0 by rewrite gt_eqF.
  have he := congr1 (fun q : R => q*(mass r)^-1) h.
  by rewrite !mulfK // in he.
rewrite eAvg in hd.
by rewrite (EFin_inj (measure_integral_unique hQ hd)).
Qed.

Theorem giusti_10_57_interior_divergence_gradient_endpoint :
  exists K, 0 <= K /\ forall (z : E) outer,
    0 < outer -> forall (u : X -> Y) (F f : X -> H) B G,
    0 <= B -> 0 <= G ->
    (forall s, 0 < s -> s <= outer ->
      exists a0 b0 f0,
        MY z s u a0 /\ MH z s F b0 /\ MH z s f f0 /\ f0 <= G*pow s /\
        (forall i j, wd z s (fun x => u x j) i (fun x => F x (e i) j)) /\
        (forall phi, is_elliptic_system_test (U z s) phi -> exists v : R,
          I z s (fun x => a (F x) (D z s phi x)) v /\ I z s (fun x => dotH (f x) (D z s phi x)) v)) ->
    (exists L b, I z outer (column (fun x => F x-L)) b /\ b <= B*pow outer) ->
    forall s, 0 < s -> s <= outer ->
      exists L b, I z s (column (fun x => F x-L)) b /\ b <= K*(B+G)*pow s.
Proof.
have [C [hC hOsc]] := @giusti_10_57_interior_divergence_gradient_oscillation R n k A c M0 hc hM0 hA hRank.
have hm0 : 0 < (m%:R : R) by rewrite ltr0n.
have [K [hK hRate]] := @giusti_10_39_interior_campanato_decay R C m%:R hC hm0.
exists K; split; first exact hK.
move=> z outer hOut u F f B G hB hG hData [Lc [bc [hIc hBc]]].
pose radius s := if 0 < s then Order.min s outer else outer.
have hPosR s : 0 < radius s.
  rewrite /radius; case: (ltP 0 s)=> // hs.
  by rewrite lt_min hs hOut.
have hCapR s : radius s <= outer.
  by rewrite /radius; case: (0<s)=> //; rewrite ge_min lexx orbT.
have eR s (hs : 0 < s) (hS : s <= outer) : radius s=s.
  by rewrite /radius hs (min_idPl hS).
have hExist s : exists p : H*R,
    I z (radius s) (column (fun x => F x-p.1)) p.2 /\ 0 <= p.2 /\
    forall L a0, I z (radius s) (column (fun x => F x-L)) a0 -> p.2 <= a0.
  have [_ [b [_ [_ [hF _]]]]] := @hData (radius s) (hPosR s) (hCapR s).
  have [L [b0 h0]] := @giusti_10_57_centred_gradient_moment_minimizer z (radius s) F b (hPosR s) hF.
  by exists (L,b0).
have [best hBest] := choice hExist.
pose phi s := (best s).2.
have hPos s (_ : 0 < s) : 0 <= phi s := (hBest s).2.1.
have hMono s t (ht : 0 < t) (htr : t <= s) : phi t <= phi s.
  have hs := lt_le_trans ht htr.
  have hSubR : radius t <= radius s.
    rewrite /radius ht hs le_min.
    apply/andP; split; first by rewrite ge_min htr.
    by rewrite ge_min lexx orbT.
  have hSub : U z (radius t) `<=` U z (radius s) by move=> x hx; exact: lt_le_trans hx hSubR.
  have [_ [b [_ [_ [hF _]]]]] := @hData (radius s) (hPosR s) (hCapR s).
  have hM := @giusti_10_39_shifted_column_measurable R E m k
    (mu z (radius s)) (hm z (radius s)) F (best s).1 hF.1.
  have [_ [q [hq hQ]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb
    (U z (radius s)) (U z (radius t)) hSub (@elliptic_open_ball_measurable R m z (radius t))
    (fun x => F x-(best s).1) (phi s) hM (hBest s).1.
  exact: le_trans ((hBest t).2.2 _ _ hq) hQ.
have hStep s t (ht : 0 < t) (htr : t <= s) (hsO : s <= outer) :
    phi t <= C*(real_power (t/s) (m%:R+2)*phi s+G*pow s).
  have hs := lt_le_trans ht htr.
  have hto := le_trans htr hsO.
  have [a0 [b0 [f0 [hu [hF [hf [hf0 [hDu hWeak]]]]]]]] := @hData s hs hsO.
  have hI := (hBest s).1.
  rewrite (@eR s hs hsO) in hI.
  have [L [q [hq hQ]]] := @hOsc z s t hs ht htr u F f a0 b0 f0
    hu hF hf hDu hWeak (best s).1 (phi s) hI.
  have hqt : I z (radius t) (column (fun x => F x-L)) q by rewrite (@eR t ht hto).
  apply: le_trans ((hBest t).2.2 L q hqt) _.
  apply: le_trans hQ _.
  have eP : real_power (t/s) (m%:R+2)=(t/s)^+m.+2.
    rewrite -natrD addn2.
    exact: (@real_power_natural_exponent R (t/s) m.+2 (divr_ge0 (ltW ht) (ltW hs))).
  rewrite eP.
  exact: (@ler_wpM2l R _ hC _ _ (lerD (lexx _) hf0)).
have hIc0 : I z (radius outer) (column (fun x => F x-Lc)) bc by rewrite (@eR outer hOut (lexx _)).
have hStart := le_trans ((hBest outer).2.2 Lc bc hIc0) hBc.
move=> t ht htO.
exists (best t).1,(phi t); split.
- have h := (hBest t).1.
  by rewrite (@eR t ht htO) in h.
exact: (@hRate phi outer B G hOut hB hG hPos hMono hStep hStart t ht htO).
Qed.
End InteriorDivergenceEndpoint.
