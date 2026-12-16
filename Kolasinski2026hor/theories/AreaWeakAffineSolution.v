(** MK2, Lemma 7.6. Choose one modified area integrand for
    the near-identity comparisons and Menne's affine-error estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormRegularity
  NormDifferentialUP NormHigherDifferentialUP EuclideanLebesgueDimensions MeasureRestriction
  EuclideanHomInnerCharts ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  TotalScalarLpFiniteSeminorm SymmetricForms SymmetricOperatorNorm.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace AreaIntegrand Ellipticity EllipticOperators AreaWeakDirichletSolution.
From Federer Require Import MeasureAlmostUP.
From Federer Require Import NormMetric BorelFunctionUP TotalScalarLpUP SphereIntegralParametric FiniteCoordinates EllipticSystemForms.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Menne2013 Require Import ActualHomogeneousLocalHessian.
From MK2 Require Import AreaHessianFormData AreaWeakDirichletComparison.
From MK2 Require Import AreaMenneDirichletData AreaAffineMenneMoments.
From Menne2013 Require Import ActualHomogeneousAffineHessian.
From Federer Require Import RealPower.
From Federer Require Import NormHigherDifferentialFirst NormDifferentialDirectional CurrentMapDifferential
  MeasureIntegralUP SummableRealFunctionUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AreaWeakAffineSolution.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation U r := [set x : T | NX (x-(0:T)) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m (0:T) r).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation W12 r := (@mk2_6_2_vector_w1p R m k (U r) (hU r) 2).
Local Notation Trace r := (@mk2_6_16_vector_w1p_zero_trace R m k (U r) (hU r) 2).
Local Notation Phi := (@mk2_7_2_area_integrand R m k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o NH NS GH GS).
Local Notation evG := (fun j => @ContinuousMultilinear.evaluation R j H R^o NH NS GH GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o NH NS GH GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o NH NS GH GS).
Local Notation DN f j x z := (has_norm_higher_differential NH evG ZN setT f j x z).
Local Notation first E x := (continuous_multilinear_one_operator (hZ 1%N) (E 1%N x)).
Local Notation dg r := (@mk2_6_2_L_action R m k (U r) (hU r) (U r)).

Local Notation Form := (S_m H R^o 2).
Local Notation A0 := (@mk2_6_5_laplacian_form R m k).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 NS 2).
Local Notation l2 r f := (finite_total_scalar_lp_norm (mu r) (2:R)%:E (fun x : T => NH (f x))).

Local Notation HT := (real_norm_metric_space GH).
Local Notation L2 r u := (total_scalar_lp (mu r) (2:R)%:E u).
Local Notation L r p u := (total_scalar_lp (mu r) p%:E u).

Local Notation Val := (@elliptic_form_value R H).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation I r f t := (is_measure_integral (mu r) (real_total_integrand f) t%:E).
Local Notation d r phi := (@current_map_differential R m k (U r) phi).

Local Notation JJJ := [the finType of (('I_m * 'I_k) * 'I_m)%type].
Local Notation p := (2 * m%:R).
Local Notation Len r p f := (finite_total_scalar_lp_norm (mu r) p%:E f).

Theorem mk2_7_6_weak_area_affine_hessian (comparison_threshold : R) :
  0 < comparison_threshold ->
  exists (epsilon eta Gamma : R) (G : H -> R) (D E : forall j, H -> Z j) (Hess : H -> Form) (K : R),
    0 < epsilon < Num.min (1/2) comparison_threshold /\ 0 < Gamma /\
    0 < eta <= 1 /\
    norm_class_all_orders GH GS setT G /\
    (forall j x, DN Phi j x (D j x) /\ DN G j x (E j x)) /\
    (forall j x, NH x <= eta -> D j x=E j x) /\
    (forall x u, (1-epsilon)*(NH u)^+2 <= evG 2%N [ffun _ : 'I_2 => u] (E 2%N x)
       <= (1+epsilon)*(NH u)^+2) /\
    0 < K /\
    (forall x y, ZN 2%N (E 2%N x-E 2%N y) <= K*NH (x-y)) /\
    (forall x u, (1-epsilon)*(NH u)^+2 <= Val (Hess x) u u <= (1-epsilon)^-1*(NH u)^+2) /\
    (forall x, has_norm_differential NH NS setT G x (first E x)) /\
    (forall x u, exists J : Hom H R^o,
      has_norm_differential NH NS setT (fun y => first E y u) x J /\
      forall v, J v = Hess x [tuple u;v]) /\
    first E 0 = 0 /\
    forall r (g : X -> Y) lambda, 0 < r -> 0 <= lambda ->
      (forall x y, NY (g x-g y) <= lambda*NX (x-y)) ->
      exists (u : X -> Y) (F Fg : X -> H) (W : T -> HT),
        W12 r g Fg /\ W12 r u F /\
        Trace r (fun x => u x-g x) (fun x => F x-Fg x) /\
        dg r (fun z => first E z) F 0 /\
        measure_almost_everywhere (mu r) [set x |
          has_norm_differential NX NY setT g x (Fg x) /\ NH (Fg x) <= Num.sqrt m%:R*lambda] /\
        (forall (w : X -> Y) (Fw : X -> H), W12 r w Fw -> dg r (fun z => first E z) Fw 0 ->
          (l2 r (fun x => F x-Fg x) <= (3 * l2 r (fun x => Fg x-Fw x))%R)%R) /\
        is_borel_function W /\
        measure_almost_everywhere (mu r) [set x : T | F x=W x] /\
        (forall j, L2 r (fun x => u x j)) /\
        (forall i j, L2 r (fun x => W x (coordinate_basis R i) j) /\
          has_weak_derivative (hU r) (gt_one_coordinate_multiindex i)
            (fun x => u x j) (fun x => W x (coordinate_basis R i) j)) /\
        (forall s, 0 < s -> s < r ->
          forall i j e, exists h : X -> R, L s p h /\
            has_weak_derivative (hU s) (gt_one_coordinate_multiindex e)
              (fun x => W x (coordinate_basis R i) j) h) /\
        forall (P0 : Y) (P1 : H),
          exists w : 'I_m -> 'I_k -> 'I_m -> X -> R,
            (forall i j e, L (r/2) p (w i j e) /\
              has_weak_derivative (hU (r/2)) (gt_one_coordinate_multiindex e)
                (fun x => W x (coordinate_basis R i) j) (w i j e)) /\
            Len (r/2) p (fun x : T => \sum_(j : JJJ) `|w j.1.1 j.1.2 j.2 x|) <=
              Gamma * real_power r (-2-m%:R+1/2) * Len r 1 (fun x : T => NY (u x-(P1 x+P0))).
Proof.
move=> hComp0.
have hm0 : (0:R) < m%:R by rewrite ltr0n.
have hp : (2:R) <= p.
  rewrite -{1}[(2:R)]mulr1 (ler_pM2l (ltr0n R 2)).
  by rewrite ler1n.
have hmP : (m%:R:R) < p by rewrite -{1}[m%:R]mul1r ltr_pM2r ?ltr1n.
have [Aloc [eLoc [hLoc [heLoc hLocal]]]] := @menne_3_6_actual_homogeneous_local_hessian R n k p hp hmP.
have [Aaff [eAff [Gamma [hAff [heAff [hGamma hAffine]]]]]] :=
  @menne_3_6_actual_homogeneous_affine_hessian R n k p hp hmP.
have hEqForm (A : Form) :
    (forall v w, Val A v w=@euclidean_hom_inner_product R m k v w) -> A=A0.
  move=> hA; apply: sform_ext=> /tupleP [x t]; case/tupleP: t=> y t; rewrite (tuple0 t).
  change (Val A x y=Val A0 x y).
  by rewrite hA mk2_6_5_laplacian_form_value.
rewrite (hEqForm _ hLoc) in hLocal.
rewrite (hEqForm _ hAff) in hAffine.
pose c := comparison_threshold.
have hc0 : 0 < c := hComp0.
pose d := Num.min (Num.min eAff eLoc) (Num.min (1/2:R) c).
have hh : (0:R) < 1/2 by rewrite divr_gt0 ?ltr0n.
have hD0 : 0 < d by rewrite /d !lt_min heAff heLoc hh hc0.
pose epsilon := d/2.
have he0 : 0 < epsilon by rewrite /epsilon divr_gt0 ?ltr0n.
have heD : epsilon < d by rewrite /epsilon; lra.
have heMin : epsilon < Num.min (1/2:R) c.
  apply: lt_le_trans heD _; by rewrite /d ge_min lexx orbT.
have heHalf : epsilon <= 1/2 by have := heMin; rewrite lt_min=> /andP[h _]; exact: ltW.
have heLocal : epsilon <= eLoc.
  by apply: le_trans (ltW heD) _; rewrite /d !ge_min lexx !orbT.
have heAffine : epsilon <= eAff by apply: le_trans (ltW heD) _; rewrite /d !ge_min lexx.
have [eta [G [D [E [Hess [K h]]]]]] := @mk2_7_6_menne_dirichlet_data R n k epsilon
  (introT andP (conj he0 heHalf)).
move: h=> [hEta [hG [hDE [hSame [hEll [hNear [hK [hKlip [hH0 [hSlot [hN [hClose [hBound [hDiff [hFullEll [hFirst [hPart [hDG0 hSol]]]]]]]]]]]]]]]]]].
have hNorm : 0 <= 1+epsilon := addr_ge0 ler01 (ltW he0).
have hNearLoc x : (op (Hess x-A0)%R <= eLoc%:E)%E.
  apply: le_trans (hClose x) _; by rewrite lee_fin.
have hNearAff x : (op (Hess x-A0)%R <= eAff%:E)%E.
  apply: le_trans (hClose x) _; by rewrite lee_fin.
exists epsilon,eta,Gamma,G,D,E,Hess,K; split; first by rewrite he0 heMin.
split; first exact hGamma.
split; first exact hEta.
split; first exact hG.
split; first exact hDE.
split; first exact hSame.
split; first exact hEll.
split; first exact hK.
split; first exact hKlip.
split; first exact hFullEll.
split; first exact hFirst.
split; first exact hPart.
split; first exact hDG0.
move=> r g lambda hr hlam hL.
have [u [F [Fg [W h]]]] := hSol r g lambda hr hlam hL.
move: h=> [hg [hu [hTrace [hSta [hgAe [hComp [hBorel [hAE [hU2 [hF2 [b [hB hEq]]]]]]]]]]]].
exists u,F,Fg,W; split; first exact hg.
split; first exact hu.
split; first exact hTrace.
split; first exact hSta.
split; first exact hgAe.
split; first exact hComp.
split; first exact hBorel.
split; first exact hAE.
split; first exact hU2.
split; first exact hF2.
split.
- move=> s hs hsr i j v.
  exact: (hLocal G E Hess K (1+epsilon) (fun j x => (hDE j x).2) hSlot (ltW hK) hNorm
    hN hBound hNearLoc hDiff (0:T) r u W b hr hBorel hU2 hF2 hB hEq s hs hsr v i j).
move=> P0 P1.
have [_ [_ [hA hB1]]] := @mk2_7_6_menne_affine_moments R m k (0:T) r u W P0 P1 isT hr hU2 hF2.
have [w [hW hLen]] := hAffine G E Hess K (1+epsilon) (fun j x => (hDE j x).2) hSlot
  (ltW hK) hNorm hN hBound hNearAff hDiff (0:T) r u W P0 P1 b _ _ hr hBorel hU2 hF2 hB hEq hA hB1.
exists w; split; first exact hW.
have hm : (m%:R:R) != 0 by rewrite pnatr_eq0.
have e : (1 - m%:R / p : R) = 1 / 2.
  have hh2 : (m%:R:R) / (2 * m%:R) = 1 / 2 by rewrite [2 * m%:R]mulrC invfM mulrA mulfV ?mul1r.
  have hHalf : (1/2:R)+1/2 = 1 by rewrite -splitr.
  rewrite hh2.
  transitivity ((1/2:R)+1/2-1/2); first by rewrite hHalf.
  by rewrite addrK.
rewrite e in hLen.
have he (q : R) : -(q+(1/2)+1) = -2-q+1/2.
  clear; lra.
by rewrite he in hLen.
Qed.
End AreaWeakAffineSolution.
