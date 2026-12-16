(** MK2, Lemma 7.6. Apply Menne's local weak-Hessian
    theorem to the actual solution for the modified area integrand. *)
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
From MK2 Require Import DirichletBorelHessianData.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AreaLocalWeakHessian.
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

Theorem mk2_7_6_weak_area_local_hessian p :
  2 <= p -> m%:R < p ->
  exists (epsilon eta : R) (G : H -> R) (D E : forall j, H -> Z j) (Hess : H -> Form),
    0 < epsilon <= 1/2 /\ 0 < eta <= 1 /\
    norm_class_all_orders GH GS setT G /\
    (forall j x, DN Phi j x (D j x) /\ DN G j x (E j x)) /\
    (forall j x, NH x <= eta -> D j x=E j x) /\
    (forall x u, (1-epsilon)*(NH u)^+2 <= evG 2%N [ffun _ : 'I_2 => u] (E 2%N x)
       <= (1+epsilon)*(NH u)^+2) /\
    (forall x, ZN 2%N (E 2%N x-D 2%N 0) <= epsilon) /\
    (exists K : R, 0 < K /\ forall x y, ZN 2%N (E 2%N x-E 2%N y) <= K*NH (x-y)) /\
    Hess 0=A0 /\
    (forall x, (op (Hess x-A0)%R <= epsilon%:E)%E) /\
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
        forall s, 0 < s -> s < r ->
          forall i j e, exists h : X -> R, L s p h /\
            has_weak_derivative (hU s) (gt_one_coordinate_multiindex e)
              (fun x => W x (coordinate_basis R i) j) h.
Proof.
move=> hp hmP.

have [Alap [eps [hLap [he hMenne]]]] :=
  @menne_3_6_actual_homogeneous_local_hessian R n k p hp hmP.
have eA : Alap=A0.
  apply: sform_ext=> /tupleP [x t]; case/tupleP: t=> y t; rewrite (tuple0 t).
  change (elliptic_form_value Alap x y=elliptic_form_value A0 x y).
  by rewrite hLap mk2_6_5_laplacian_form_value.
rewrite eA in hMenne.
pose epsilon := Num.min eps (1/2:R).
have heHalf : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
have he0 : 0 < epsilon by rewrite /epsilon lt_min he heHalf.
have he1 : epsilon <= 1/2 by rewrite /epsilon ge_min lexx orbT.
have he2 : epsilon <= eps by rewrite /epsilon ge_min lexx.
have [eta [G [D [E [Hess0 h]]]]] :=
  @mk2_7_6_weak_area_dirichlet_comparison R n k epsilon (introT andP (conj he0 he1)).
move: h=> [hEta [hG [hDE [hSame [hEll [hNear [hLip [hH0 [hHc hSol]]]]]]]]].
have [Hess [hSlot [hNorm [hH0' [hNear' [hBound [_ [hDiff _]]]]]]]] :=
  @mk2_7_6_actual_area_hessian_forms_with_slots R n k G D E eta epsilon (ltW (andP hEta).1)
    hDE hSame hEll hNear.
have [K [hK hKlip]] := hLip.
have hM0 : 0 <= 1+epsilon := addr_ge0 ler01 (ltW he0).
have hN0 x : ZN 2%N (E 2%N x) <= 1+epsilon.
  have h := hBound x.
  by rewrite hNorm lee_fin in h.
have hNearE x : (op (Hess x-A0)%R <= eps%:E)%E.
  have hEE : (epsilon%:E <= eps%:E)%E by rewrite lee_fin.
  exact (le_trans (hNear' x) hEE).
have hDiffE x y : (op (Hess x-Hess y)%R <= (K*NH (x-y))%:E)%E.
  by rewrite hDiff lee_fin; exact: hKlip.
exists epsilon,eta,G,D,E,Hess; split; first by rewrite he0 he1.
split; first exact hEta.
split; first exact hG.
split; first exact hDE.
split; first exact hSame.
split; first exact hEll.
split; first exact hNear.
split; first exact hLip.
split; first exact hH0'.
split; first exact hNear'.
move=> r g lambda hr hlam hL.
have [u [F [Fg [hg [hu [hTrace [hSta [hgAe hComp]]]]]]]] := hSol r g lambda hr hlam hL.
have [W [b [hBorel [hAE [hU2 [hF2 [hB hEq]]]]]]] :=
  @mk2_7_6_borel_menne_gradient_data R m k (0:T) r u F (fun z => first E z) hr hu hSta.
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
move=> s hs hsr i j e.
exact: (hMenne G E Hess K (1+epsilon) (fun j x => (hDE j x).2)
  hSlot (ltW hK) hM0 hN0 hBound hNearE hDiffE (0:T) r u W b
  hr hBorel hU2 hF2 hB hEq s hs hsr e i j).
Qed.
End AreaLocalWeakHessian.
