(** MK2, Lemma 7.6. For the actual modified integrand,
    the weak Dirichlet solution satisfies the comparison with
    every stationary Sobolev map, with the printed factor three. *)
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
From MK2 Require Import AreaHessianFormData DirichletComparisonFactor.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AreaWeakDirichletComparison.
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

Theorem mk2_7_6_weak_area_dirichlet_comparison (epsilon : R) :
  0 < epsilon <= 1/2 ->
  exists (eta : R) (G : H -> R) (D E : forall j, H -> Z j) (Hess : H -> Form),
    0 < eta <= 1 /\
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
        forall (w : X -> Y) (Fw : X -> H), W12 r w Fw -> dg r (fun z => first E z) Fw 0 ->
          (l2 r (fun x => F x-Fg x) <= (3 * l2 r (fun x => Fg x-Fw x))%R)%R.
Proof.
move=> he.
have [he0 heHalf] := andP he.
have he1 : 0 < epsilon < 1 by apply/andP; split=> //; lra.
have [eta [G [D [E h]]]] := @mk2_7_6_weak_area_dirichlet_solution R n k epsilon he1.
move: h=> [hEta [hG [hDE [hSame [hEll [hNear [hLip hSolution]]]]]]].
have [Hess [hH0 [hHclose [hUpper [hLower [hNorm hSlots]]]]]] :=
  @mk2_7_6_actual_area_hessian_forms R n k G D E eta epsilon (ltW (andP hEta).1)
    hDE hSame hEll hNear.
exists eta,G,D,E,Hess; split; first exact hEta.
split; first exact hG.
split; first exact hDE.
split; first exact hSame.
split; first exact hEll.
split; first exact hNear.
split; first exact hLip.
split; first exact hH0.
split; first exact hHclose.
move=> r g lambda hr hlam hL.
have [u [F [Fg [hG12 [hU12 [hTrace [hSta hAe]]]]]]] := hSolution r g lambda hr hlam hL.
exists u,F,Fg; split; first exact hG12.
split; first exact hU12.
split; first exact hTrace.
split; first exact hSta.
split; first exact hAe.
move=> w Fw hW12 hWSta.
exact: (@mk2_7_6_dirichlet_comparison_factor_three R m k (U r) (hU r)
  g u w (fun z => first E z) Hess Fg F Fw epsilon
  (@gt_ball_lebesgue_measurable R m (0:T) r) (introT andP (conj (ltW he0) heHalf))
  hUpper hLower hSlots hG12 hU12 hW12 hTrace hSta hWSta).
Qed.
End AreaWeakDirichletComparison.
