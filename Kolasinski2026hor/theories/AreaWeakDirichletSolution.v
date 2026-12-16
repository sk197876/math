(** MK2, Lemma 7.6. Choose the smooth modified area integrand
    before the ball and boundary data. Its weak Dirichlet solution
    comes from the direct method on the original ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanBallVolume MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureAlmostUP CoveringFamilyUP MetricClosedBalls TopologicalBorel BorelFunctionUP
  SummableRealFunctionUP SymmetricMonomialTuples Distributions DistributionIteratedDerivative
  ModuleQuotient SubspaceCarrier TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpClosure ExtendedRealOrderLimit
  EuclideanHomInnerCharts ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  NormHigherDifferentialUP NormRegularity RealPower.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative PotentialMorreyMollification.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient SquareIntegrableFields
  FiniteHilbertProduct DirichletTestGradientEmbedding DirichletVolumeFunctional DirichletTestPoincare.
From MK2 Require Import VectorSobolevTrace AreaIntegrand AreaDirichletEnergy EllipticOperators
  DirichletGradientFields DirichletAutonomousMinimum DirichletStationaryDistribution LipschitzBoundaryGradient.
From MK2 Require Import DirichletVectorTrace.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AreaWeakDirichletSolution.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation U r := [set x : T | NX (x-(0:T)) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m (0:T) r).
Local Notation leb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation hm r := (measure_restrict_is_measure leb (U r)).
Local Notation coord := (@coordinate_basis R m).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation Hf := (GRing.Lmodule.clone R (T -> R^o) _).
Local Notation S r := (@giusti_ltwo_subspace R T (mu r) (hm r)).
Local Notation valF r := (@subspace_val R Hf (S r)).
Local Notation L r := (total_scalar_lp (mu r) (2:R)%:E).
Local Notation Grad r := (@mk2_7_6_gradient_field R m k T (mu r) (hm r)).
Local Notation W12 r := (@mk2_6_2_vector_w1p R m k (U r) (hU r) 2).
Local Notation Trace r := (@mk2_6_16_vector_w1p_zero_trace R m k (U r) (hU r) 2).
Local Notation Phi := (@mk2_7_2_area_integrand R m k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation HT := (real_norm_metric_space GH).
Local Notation ST := (real_norm_metric_space GS).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o NH NS GH GS).
Local Notation evG := (fun j => @ContinuousMultilinear.evaluation R j H R^o NH NS GH GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o NH NS GH GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o NH NS GH GS).
Local Notation DN f j x z := (has_norm_higher_differential NH evG ZN setT f j x z).
Local Notation first E x := (continuous_multilinear_one_operator (hZ 1%N) (E 1%N x)).
Local Notation dg r := (@mk2_6_2_L_action R m k (U r) (hU r) (U r)).

Theorem mk2_7_6_weak_area_dirichlet_solution (epsilon : R) :
  0 < epsilon < 1 ->
  exists (eta : R) (G : H -> R) (D E : forall j, H -> Z j),
    0 < eta <= 1 /\
    norm_class_all_orders GH GS setT G /\
    (forall j x, DN Phi j x (D j x) /\ DN G j x (E j x)) /\
    (forall j x, NH x <= eta -> D j x=E j x) /\
    (forall x u, (1-epsilon)*(NH u)^+2 <= evG 2%N [ffun _ : 'I_2 => u] (E 2%N x)
       <= (1+epsilon)*(NH u)^+2) /\
    (forall x, ZN 2%N (E 2%N x-D 2%N 0) <= epsilon) /\
    (exists K : R, 0 < K /\ forall x y, ZN 2%N (E 2%N x-E 2%N y) <= K*NH (x-y)) /\
    forall r (g : X -> Y) lambda, 0 < r -> 0 <= lambda ->
      (forall x y, NY (g x-g y) <= lambda*NX (x-y)) ->
      exists (u : X -> Y) (F Fg : X -> H),
        W12 r g Fg /\ W12 r u F /\
        Trace r (fun x => u x-g x) (fun x => F x-Fg x) /\
        dg r (fun z => first E z) F 0 /\
        measure_almost_everywhere (mu r) [set x |
          has_norm_differential NX NY setT g x (Fg x) /\ NH (Fg x) <= Num.sqrt m%:R*lambda].
Proof.
move=> /andP [hEps hEps1].
have hmPos : (0 < m)%N := ltn0Sn n.
have he : 0 < epsilon <= 1 := introT andP (conj hEps (ltW hEps1)).
have [eta [G [D [E h]]]] := @mk2_7_6_normalized_area_data R n k epsilon he.
move: h=> [hEta [hG [hDE [hSame [hEll [hLip [hG0 [hDG0 [hEnergy [hCont [hNear [hGrowth hBorel]]]]]]]]]]]].
exists eta,G,D,E; split; first exact hEta.
split; first exact hG.
split; first exact hDE.
split; first exact hSame.
split; first exact hEll.
split; first exact hNear.
split; first exact hLip.
move=> r g lambda hr hLambda hLipg.
have hB : borel_set (U r : set T).
  have e : U r = metric_open_ball (0:T) r.
    by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
  rewrite e; exact: open_borel_set (metric_open_ball_open (0:T) r).
have hMeas := @gt_ball_lebesgue_measurable R m (0:T) r.
pose mass := @euclidean_unit_ball_volume R m * r^+m.
have hPos : 0 < mass := mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 _ hr).
have hMass : Leb (U r : set T)=mass%:E.
  have e : U r = [set z : T | `|z-(0:T)| < r] by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
  by rewrite e; exact: euclidean_ball_measure.
have hMassE : mu r setT=mass%:E by rewrite /measure_restrict setIT.
pose rho := real_power (mass / @euclidean_unit_ball_volume R m) (m%:R)^-1.
have hR : 0 <= rho := real_power_nonnegative _ _.
have hP := @giusti_10_62_poincare_on_actual_tests R m k (U r) (hU r) hB mass hmPos hPos hMass.
have [Dg [hGL [hGweak hGa]]] :=
  @mk2_7_6_lipschitz_boundary_gradient R m k (0:T) r g lambda hmPos hr hLambda hLipg.
have hc : 0 < 1-epsilon by rewrite subr_gt0.
have hC : 0 <= 1+epsilon := addr_ge0 ler01 (ltW hEps).
have hf0 : 0 <= G 0 by rewrite hG0.
have hGd j x := (hDE j x).2.
have [v [Dv [phi [hv [hDv [_ hSta]]]]]] :=
  @mk2_7_6_dirichlet_integral_minimizer R m k (U r) (hU r) Dg mass rho
    (ltW hPos) hMassE hR hP G E (1-epsilon) (1+epsilon) hc hC hf0
    (norm_class_continuous (hG 0%N)) hEnergy hGd hCont hEll hGrowth hBorel.
pose u x := g x+v x.
pose F := Grad r (Dg+Dv).
pose Fg := Grad r Dg.
pose Fv := Grad r Dv.
have eF : F = (fun x => Fg x+Fv x).
  apply: funext=> x.
  have h := @mk2_7_6_gradient_field_linear R m k T (mu r) (hm r) 1 Dg Dv x.
  by rewrite /F /Fg /Fv !scale1r in h.
have eGrad (D0 : {ffun I -> subspace_space (S r)}) (ij : I) :
    (fun x => Grad r D0 x (coord ij.1) ij.2)=valF r (D0 ij).
  case: ij=> i j; apply: funext=> x.
  exact: (@mk2_7_6_gradient_field_entry R m k T (mu r) (hm r) D0 x i j).
have hLg (ij : I) : L r (fun x => Fg x (coord ij.1) ij.2).
  by rewrite /Fg eGrad; exact: (@subspace_valP R Hf (S r) (Dg ij)).
have hLv (ij : I) : L r (fun x => Fv x (coord ij.1) ij.2).
  by rewrite /Fv eGrad; exact: (@subspace_valP R Hf (S r) (Dv ij)).
have hTrace : Trace r v Fv.
  apply: (@mk2_7_6_vector_zero_trace_of_coordinates R m k (U r) (hU r) hMeas v Fv (fun l j => phi l j)).
  - exact: hv.
  move=> ij; split; first exact: hLv.
  have [hW hApprox] := hDv ij.
  split; first by rewrite /Fv eGrad.
  have eP x : Fv x (coord ij.1) ij.2=valF r (Dv ij) x :=
    congr1 (fun f : T -> R^o => f x) (eGrad Dv ij).
  pose norm := finite_total_scalar_lp_norm (mu r) (2:R)%:E.
  have hL (f : nat -> T -> R^o) :
      extended_order_limit (fun l => (norm (fun x => f l x-valF r (Dv ij) x))%:E) 0 ->
      extended_order_limit (fun l => (norm (fun x => f l x-Fv x (coord ij.1) ij.2))%:E) 0.
    move=> hL0.
    have e (l : nat) : (fun x => f l x-Fv x (coord ij.1) ij.2) =
        (fun x => f l x-valF r (Dv ij) x).
      by apply: funext=> x; rewrite eP.
    have eS : (fun l => (norm (fun x => f l x-Fv x (coord ij.1) ij.2))%:E) =
        (fun l => (norm (fun x => f l x-valF r (Dv ij) x))%:E).
      by apply: funext=> l; rewrite e.
    by rewrite eS.
  exact: hL hApprox.
have hG12 : W12 r g Fg.
  apply: (@mk2_7_6_vector_sobolev_of_coordinates R m k (U r) (hU r) hMeas g Fg hGL)=> ij.
  split; first exact: hLg.
  by rewrite /Fg eGrad; exact: hGweak.
exists u,F,Fg; split; first exact hG12.
split.
- apply: (@mk2_7_6_vector_sobolev_of_coordinates R m k (U r) (hU r) hMeas u F).
  + move=> j; have e : (fun x => u x j)=(fun x => g x j+v x j).
      by apply: funext=> x; rewrite /u !ffunE.
    rewrite e; exact: (@total_scalar_lp_add R T (mu r) (hm r) (2:R)%:E _ _ (hGL j) (hv j).1).
  move=> ij.
  have e : (fun x => F x (coord ij.1) ij.2) =
      fun x => Fg x (coord ij.1) ij.2+Fv x (coord ij.1) ij.2.
    by apply: funext=> x; rewrite eF hom_addE !ffunE.
  rewrite e; split.
  + exact: (@total_scalar_lp_add R T (mu r) (hm r) (2:R)%:E _ _ (hLg ij) (hLv ij)).
  have eu : (fun x => u x ij.2)=(fun x => g x ij.2+v x ij.2).
    by apply: funext=> x; rewrite /u !ffunE.
  rewrite eu.
  have hWg : has_weak_derivative (hU r) (gt_one_coordinate_multiindex ij.1)
      (fun x => g x ij.2) (fun x => Fg x (coord ij.1) ij.2).
    by rewrite /Fg eGrad; exact: hGweak.
  have hWv : has_weak_derivative (hU r) (gt_one_coordinate_multiindex ij.1)
      (fun x => v x ij.2) (fun x => Fv x (coord ij.1) ij.2).
    by rewrite /Fv eGrad; exact: (hDv ij).1.
  exact: (@weak_derivative_add R m (U r) (hU r) 1%N (gt_one_coordinate_multiindex ij.1)
    _ _ _ _ hWg hWv).
split.
- have eu : (fun x => u x-g x)=v by apply: funext=> x; rewrite /u [g x+v x]addrC addrK.
  have eg : (fun x => F x-Fg x)=Fv by apply: funext=> x; rewrite eF [Fg x+Fv x]addrC addrK.
  by rewrite eu eg.
split; last exact hGa.
exact: (@mk2_7_6_test_gradient_stationarity_distribution R m k (U r) (hU r) hMeas (fun z => first E z) F hSta).
Qed.
End AreaWeakDirichletSolution.
