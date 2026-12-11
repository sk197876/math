(** Giusti (2003), section 10.2, proof of (10.38)–(10.39).
    In the homogeneous comparison, the actual weak Hessian is
    the difference of the original and zero-trace Hessians.
    Identify it with the derivatives of the harmonic map. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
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
From Giusti2003 Require Import InteriorVolumeHessianDifference InteriorHomogeneousComparison BoundaryHessianColumnAssembly.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorVolumeHessianSplit.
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
Local Notation coordSq W := (fun x => \sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).
Variable A : S_m H R^o 2.
Variables c M0 : R.
Hypotheses (hc : 0 < c) (hM0 : 0 <= M0) (hA : (op A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A).

Theorem giusti_10_38_interior_volume_hessian_split :
  exists C, 0 <= C /\ forall (z : E) r, 0 < r ->
  forall (u g : X -> Y) (F : X -> H) (W : 'I_m -> 'I_m -> 'I_k -> X -> R) a0 b0 g0,
    MY z r u a0 -> MH z r F b0 -> MY z r g g0 ->
    (forall i j, wd z r (fun x => u x j) i (fun x => F x (e i) j)) ->
    (forall i l j, wd z r (fun x => F x (e l) j) i (W i l j)) ->
    (forall phi, is_elliptic_system_test (U z r) phi -> exists v : R,
      I z r (fun x => a (F x) (D z r phi x)) v /\ I z r (fun x => dotY (g x) (phi x)) v) ->
  exists (v : X -> Y) (Z : 'I_m -> X -> H) q,
    is_constant_elliptic_harmonic (U z r) A v /\
    (forall i, exists qi, MH z r (Z i) qi) /\ I z r (sq Z) q /\ 0 <= q <= C*g0 /\
    measure_almost_everywhere (mu z r) [set x : E |
      forall i, D z r (Dw z r v i) x = col (transpose W) i x-Z i x].
Proof.
have [C [hC hComp]] := @giusti_10_34_ball_volume_hessian_comparison R n k A M0 c hM0 hA hc hRank.
exists C; split; first exact hC.
move=> z r hr u g F W a0 b0 g0 hu hF hg hDu hD2 hWeak.
have eU : U z r=[set x : E | NX (x-z)<r].
  apply/seteqP; split=> x; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have hg0 : M z r YT g /\ I z r (fun x => (NY (g x))^+2) g0 := hg.
rewrite eU in hg0.
have ht := @hComp z r hr g g0 hg0.
destruct ht as (v & G & theta & a1 & b1 & aj & bj & Z & q & hv & hG & hDv & hEq & _ & _ & _ & _ & _ & _ & _ & hZ & hI & hQ).
rewrite -?eU in hv hG hEq hI.
have hTr (V : set E) (hV : forall x, V x -> norm_domain_interior NX V x)
    (eV : V=U z r) i f w : @has_weak_derivative R m V hV 1%N
      (gt_one_coordinate_multiindex i) f w -> wd z r f i w.
  move: hV; rewrite eV=> hV.
  by have -> : hV=hU z r := Prop_irrelevance _ _.
have hGv i j : wd z r (fun x => v x j) i (fun x => G x (e i) j).
  exact: (@hTr [set x : E | NX (x-z)<r] _ (esym eU) i _ _ (hDv i j)).
have hZW i l j : wd z r (fun x => G x (e l) j) i (Z i l j).
  exact: (@hTr [set x : E | NX (x-z)<r] _ (esym eU) i _ _ (hZ i l j).2).
have hEq0 phi (hPhi : is_elliptic_system_test (U z r) phi) : exists s,
    I z r (fun x => a (F x) (D z r phi x)) s /\ I z r (fun x => a (G x) (D z r phi x)) s.
  have [s [hs hS]] := @hWeak phi hPhi.
  have [t [ht hT]] := @hEq phi hPhi.
  have e := EFin_inj (Federer.MeasureIntegralUniqueness.measure_integral_unique hS hT).
  exists s; split; first exact hs.
  by rewrite e.
have hD2' (G0 : X -> H) (V : 'I_m -> 'I_m -> 'I_k -> X -> R) :
    (forall i l j, wd z r (fun x => G0 x (e l) j) i (V i l j)) ->
    forall i l j, wd z r (fun x => G0 x (e l) j) i (fun x => col V i x (e l) j).
  move=> h i l j.
  have eq : (fun x => col V i x (e l) j) = V i l j by apply: funext=> x; rewrite giusti_10_61_assembled_gradientE.
  by rewrite eq.
have hStrong : is_strongly_elliptic_form A.
  exists c; exact: (@elliptic_legendre_hadamard_sufficiency R m k A c hc hRank).
have [w [hW hX]] := @giusti_10_38_interior_hessian_difference R m k z r hr A hStrong
  u v F G (col W) (col Z) a0 a1 b0 b1 hu hv hF hG hDu hGv
  (hD2' F W hD2) (hD2' G Z hZW) hEq0.
have hIt : I z r (coordSq (transpose Z)) q.
  apply: (measure_integral_graph_equivalent _ hI)=> x p.
  by rewrite !real_total_integrand_graph exchange_big.
have hZL i l j := (hZ i l j).1.
rewrite -?eU in hZL.
have [b [hb _]] := @giusti_10_38_assembled_hessian_moments R E m k (mu z r) (hm z r) (transpose Z) q
  (fun i l j => hZL l i j) hIt.
exists w,(col (transpose Z)),q; split; first exact hW.
split; first by move=> i; exists (b i); exact: hb i.
split.
- apply: (measure_integral_graph_equivalent _ hIt)=> x p.
  have e0 : sq (col (transpose Z)) x = coordSq (transpose Z) x :=
    @giusti_10_30_assembled_hessian_square R E m k (transpose Z) x.
  by rewrite !real_total_integrand_graph e0.
split; first exact hQ.
apply: (@measure_almost_everywhere_mono R E (mu z r) (hm z r) _ _ _ hX)=> x hx i.
apply: hom_ext=> y.
have hE l : D z r (Dw z r w i) x (e l) = (col (transpose W) i x-col (transpose Z) i x) (e l).
  apply/ffunP=> j.
  by rewrite (hx l i j) !giusti_10_32_hom_difference_entry !giusti_10_61_assembled_gradientE.
have hSum (H0 : H) : H0 y = \sum_l y l *: H0 (e l).
  rewrite -{1}(Federer.EuclideanCoordinateTopology.euclidean_coordinate_expansion y) linear_sum.
  by apply: eq_bigr=> l _; rewrite linearZ.
rewrite !hSum.
by apply: eq_bigr=> l _; rewrite hE.
Qed.
End InteriorVolumeHessianSplit.
