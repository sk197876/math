(** MK2, Lemma 7.6. Choose the interior class-one
    representative of the actual weak area solution. *)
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
From Federer Require Import AdmissibleDeformationRectifiableRestriction NormMetric BorelFunctionUP TotalScalarLpUP SphereIntegralParametric FiniteCoordinates EllipticSystemForms.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Menne2013 Require Import ActualHomogeneousLocalHessian.
From MK2 Require Import AreaHessianFormData AreaWeakDirichletComparison.
From Federer Require Import NormClassOneUP MeasureAlmostBasic RestrictedApproximateTangent EuclideanLebesgueDimensions.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction.
From MK2 Require Import AreaLocalWeakHessian AreaSobolevContinuousVector.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AreaClassicalLocalSolution.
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
Local Notation hm r := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) (U r)).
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

Theorem mk2_7_6_classical_local_area_solution :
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
      exists (u : X -> Y) (F Fg : X -> H),
        W12 r g Fg /\ W12 r u F /\
        Trace r (fun x => u x-g x) (fun x => F x-Fg x) /\
        dg r (fun z => first E z) F 0 /\
        measure_almost_everywhere (mu r) [set x |
          has_norm_differential NX NY setT g x (Fg x) /\ NH (Fg x) <= Num.sqrt m%:R*lambda] /\
        (forall (w : X -> Y) (Fw : X -> H), W12 r w Fw -> dg r (fun z => first E z) Fw 0 ->
          (l2 r (fun x => F x-Fg x) <= (3 * l2 r (fun x => Fg x-Fw x))%R)%R) /\
        forall s, 0 < s -> s < r ->
          exists (v : X -> Y) (Dv : X -> H),
            is_norm_class_one_field NX NY (U s) v Dv /\
            measure_almost_everywhere (mu s) [set x : T | v x=u x] /\
            measure_almost_everywhere (mu s) [set x : T | Dv x=F x].
Proof.
pose p : R := 2 * m%:R.
have hm0 : (0:R) < m%:R by rewrite ltr0n.
have hp : 2 <= p.
  have hm1 : (1:R) <= m%:R by rewrite ler1n.
  by move: (ler_wpM2l (ler0n R 2) hm1); rewrite mulr1.
have hmP : m%:R < p.
  by rewrite /p -{1}[m%:R]mul1r ltr_pM2r ?ltr1n.
have [eps [eta [G [D [E [Hess h]]]]]] := @mk2_7_6_weak_area_local_hessian R n k p hp hmP.
move: h=> [he [hEta [hG [hDE [hSame [hEll [hNear [hLip [hH0 [hHc hSol]]]]]]]]]].
exists eps,eta,G,D,E,Hess; split; first exact he.
split; first exact hEta.
split; first exact hG.
split; first exact hDE.
split; first exact hSame.
split; first exact hEll.
split; first exact hNear.
split; first exact hLip.
split; first exact hH0.
split; first exact hHc.
move=> r g lambda hr hlam hL.
have [u [F [Fg [W h]]]] := hSol r g lambda hr hlam hL.
move: h=> [hg [hu [hTrace [hSta [hgAe [hComp [hBorel [hAE [hU2 [hF2 hHess]]]]]]]]]].
exists u,F,Fg; split; first exact hg.
split; first exact hu.
split; first exact hTrace.
split; first exact hSta.
split; first exact hgAe.
split; first exact hComp.
move=> s hs hsr.
pose t := (s+r)/2.
have hst : s < t by rewrite /t; lra.
have ht := lt_trans hs hst.
have htr : t < r by rewrite /t; lra.
have hSub : U t `<=` U r by move=> x hx; exact: lt_trans hx htr.
have hu2 j := (@gt_ball_lp_restriction R m (0:T) 2 t r _ (ler1n R 2) (ltW htr) (hU2 j)).1.
have hf2 i j : L2 t (fun x => W x (coordinate_basis R i) j) /\
  has_weak_derivative (hU t) (gt_one_coordinate_multiindex i)
    (fun x => u x j) (fun x => W x (coordinate_basis R i) j).
  split; first exact: (@gt_ball_lp_restriction R m (0:T) 2 t r _ (ler1n R 2) (ltW htr) (hF2 i j).1).1.
  exact: (@giusti_10_3_weak_derivative_restrict R m (U t) (U r) (hU t) (hU r)
    hSub 1%N (gt_one_coordinate_multiindex i) _ _ (hF2 i j).2).
pose I := [the finType of (('I_m * 'I_k) * 'I_m)%type].
have [w hW] := choice (fun j : I => hHess t ht htr j.1.1 j.1.2 j.2).
have hW' i j e := hW ((i,j),e).
have [v [Dv [hD [hv hDW]]]] := @mk2_7_6_continuous_weak_hessian_vector R m k (0:T)
  s t p u W (fun i j e => w ((i,j),e)) isT hmP hs hst hu2 hf2 hW'.
exists v,Dv; split; first exact hD.
split; first exact hv.
have eMu : measure_restrict (mu r) (U s)=mu s.
  rewrite measure_restrict_intersection setIidr //.
  by move=> x hx; exact: lt_trans hx hsr.
have hAW : measure_almost_everywhere (mu s) [set x : T | F x=W x].
  rewrite -eMu.
  exact: (@measure_restrict_almost_everywhere R T (mu r) (hm r) (U s) _ hAE).
have hBoth := @measure_almost_everywhere_and R T (mu s) (hm s) _ _ hDW hAW.
apply: (@measure_almost_everywhere_mono R T (mu s) (hm s) _ _ _ hBoth)=> x [h1 h2].
exact (etrans h1 (esym h2)).
Qed.
End AreaClassicalLocalSolution.
