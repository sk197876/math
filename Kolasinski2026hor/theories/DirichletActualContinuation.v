(** MK2, Lemma 6.11, pp. 18–19, (2)–(5). Solve the
    signed zero-trace Dirichlet equation along the actual
    coefficient path by the method of continuity. *)
From mathcomp Require Import all_boot all_order all_algebra finmap generic_quotient
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume InnerMetric InnerNorm InnerProductUP InnerNormedTopology InnerNormInequalities
  InnerNormTopologyAdapters HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP FiniteCoordinates Hom
  CurrentMapDifferential SymmetricForms SymmetricOperatorNorm SymmetricOperatorNormUP EllipticSystemForms EllipticSymbolOperator
  EllipticEnergyComparison ClassOneWeakHarmonic CoveringFamilyUP MetricClosedBalls GradientKernelConvolution RealMetricBackground
  SubspaceCarrier ModuleQuotient MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureSubsetIntegral RestrictedIntegralIdentity SummableRealFunctionUP
  BorelFunctionUP TopologicalBorel TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevTraceGradientApproximation SobolevGradientLength.
From GT2001 Require Import SobolevNormQuotient.
From MK2 Require Import Ellipticity CoefficientPath.
From MK2 Require Import DirichletSobolevSpace DirichletSobolevCompleteness DirichletSobolevJets DirichletLoadSpace
  DirichletLaplaceRepresentatives DirichletLaplaceIsomorphism DirichletLaplaceForwardBound DirichletCoefficientData
  DirichletAffineOperators DirichletLoadOperator DirichletPathRepresentatives DirichletDensityOperator DirichletPerturbationOnClasses
  DirichletGradientFromDensity DirichletContinuationBounds DirichletJetNorms DirichletGradientLength
  DirichletQuadraticApproximation DirichletVectorTraceTests.
From Giusti2003 Require Import DirichletEuclideanMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope quotient_scope.

Section DirichletActualContinuation.
Variables (R : realType) (n k : nat) (p : R).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm0 := (@euclidean_lebesgue_is_measure R m).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation e := (@coordinate_basis R m).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Local Notation B := [set x : E | `|x|<1].
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hm0 B).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation J1 := [the finType of ('I_m * 'I_k)%type].
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation F := (GRing.Lmodule.clone R (E -> Y) _).
Local Notation G := (@mk2_6_11_sobolev_gradient R m k).
Local Notation W0 := (@mk2_6_11_sobolev_hessian R m k).
Local Notation D phi := (@current_map_differential R m k B phi).
Local Notation At a t := (@mk2_6_11_path_coefficient R m k a t).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Sub g a := (is_measure_subset_integral Leb B (real_total_integrand g) a%:E).
Local Notation P := (@mk2_6_11_load_coordinates R E k mu p).
Local Notation c a i j l b := (@elliptic_coefficient R m k a i j l b).
Local Notation dim := ((k * m * m * k)%:R : R).

Local Lemma mk2_6_11_path_close_to_laplace (a : X -> A) t x eps :
  0 <= t <= 1 -> 0 <= eps -> (op (a x-b0)%R <= eps%:E)%E ->
  (op (b0-At a t x)%R <= eps%:E)%E.
Proof.
move=> ht he hA.
apply: symmetric_operator_norm_least=> u hu.
rewrite /mk2_6_11_path_coefficient opprD addrA subrr add0r -scaleNr sform_scaleE.
change ((`|(-t)*(a x-b0)%R u|)%:E <= eps%:E)%E.
rewrite lee_fin normrM normrN (ger0_norm (andP ht).1).
have h := @symmetric_operator_norm_upper R H R^o NH GH.1 (fun y : R^o => `|y|) 2%N (a x-b0) u hu.
have h0 : `|(a x-b0)%R u| <= eps by move: (le_trans h hA); rewrite lee_fin.
apply: le_trans (ler_wpM2l (andP ht).1 h0) _.
by rewrite -[eps in leRHS]mul1r; apply: ler_wpM2r => //; exact: (andP ht).2.
Qed.

Theorem mk2_6_11_unit_ball_signed_dirichlet_path :
  2 <= p -> m%:R < p ->
  exists eps C1 C2 C3 (hB : forall x, B x -> norm_domain_interior NX B x),
    0 < eps <= 1/2 /\ 0 <= C1 /\ 0 <= C2 /\ 0 <= C3 /\
    forall (a : X -> A) Lam, 0 <= Lam ->
    (forall x, B x -> (op (a x-b0)%R <= eps%:E)%E) ->
    (forall x y, B x -> B y -> (op (a x-a y)%R <= (Lam*NX (x-y))%:E)%E) ->
    (forall t v w, is_borel_function (fun x : E => (elliptic_form_value (At a t x) v w : RT))) ->
    forall t (f : F), 0 <= t <= 1 -> P f ->
    exists v : V, @mk2_6_11_sobolev_coordinates R m k B hB p v /\
      (\sum_(j : J) N (v j) <= 2*C1*(1+C2 * C3*Lam)*N (fun x => NY (f x))) /\
      forall phi, is_elliptic_system_test B phi -> exists s : R,
        is_elliptic_energy B (At a t) (D phi) (G v) (-s) /\ Sub (fun x => dotY (phi x) (f x)) s.
Proof.
move=> hp hpDim.
have hB0 : B=metric_open_ball (0:E) 1.
  apply/seteqP; split=> x; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0 inner_norm_topologyE.
have hBB : borel_set B by rewrite hB0; apply: open_borel_set; exact: metric_open_ball_open.
have hBM : measure_measurable Leb B by rewrite hB0; exact: elliptic_open_ball_measurable.
have [hV hOmega] := @euclidean_unit_ball_volumeE R m.
have hVol : mu setT=omega%:E by rewrite /measure_restrict setIT.
have hp1 : 1 < p := lt_le_trans (ltr1n R 2) hp.
have [C [hB [hC hSolve]]]:= @mk2_6_11_unit_ball_laplace_representative R n k p hp hpDim.
have [epsG [CG [heG [hCG hGradient]]]] := @mk2_6_11_unit_ball_gradient_bound_from_volume_density R n k hB hBB p hp.
pose C1 := 1+C.
pose C2 := dim.
pose C3 := (m * k)%:R*CG.
have h1 : 0 < C1 := ltr_wpDr hC ltr01.
have h2 : 0 <= C2 := ler0n R (k * m * m * k)%N.
have h3 : 0 <= C3 := mulr_ge0 (ler0n R (m * k)%N) hCG.
pose cut := (2*C1*(C2+1))^-1.
pose eps := Num.min epsG cut.
have hDen : 0 < 2*C1*(C2+1) := mulr_gt0 (mulr_gt0 (ltr0n R 2) h1) (ltr_wpDl h2 ltr01).
have he : 0 < eps by rewrite /eps lt_min (andP heG).1 /cut invr_gt0 hDen.
have heG0 : eps <= epsG by rewrite /eps ge_min lexx.
have heCut : eps <= cut by rewrite /eps ge_min lexx orbT.
have he1 : eps <= 1/2 := le_trans heG0 (andP heG).2.
have hSmall : C1 * C2*eps <= 1/2.
  have hC12 : 0 <= C1 * C2 := mulr_ge0 (ltW h1) h2.
  apply: le_trans (ler_wpM2l hC12 heCut) _.
  rewrite /cut ler_pdivrMr //.
  have e0 : 1/2*(2*C1*(C2+1))=C1*(C2+1) by field.
  rewrite e0.
  apply: (@ler_wpM2l R C1 (ltW h1)).
  by rewrite lerDl ler01.
exists eps,C1,C2,C3,hB; split; first by rewrite he he1.
split; first exact: ltW h1.
split=> //; split=> //.
move=> a Lam hLam hNear hLip hBorel t f ht hf.
pose aDelta x := a x-b0.
have eOne x : At a 1 x=a x by rewrite /mk2_6_11_path_coefficient scale1r addrCA subrr addr0.
have hUnit : (0 <= (1:R) <= 1) by rewrite ler01 lexx.
have hAmp i j l b x (hx : B x) : `|c (aDelta x) i j l b| <= eps.
  have h := @mk2_6_11_path_entry_perturbation_bound R m k a 1 x eps hUnit (hNear x hx) i j l b.
  by move: h; rewrite eOne /aDelta /elliptic_coefficient elliptic_form_value_sub.
have hLip0 i j l b x y (hx : B x) (hy : B y) :
    `|c (aDelta x) i j l b-c (aDelta y) i j l b| <= Lam*NX (x-y).
  have h := @mk2_6_11_path_entry_lipschitz_bound R m k a 1 x y Lam hUnit (hLip x y hx hy) i j l b.
  have e0 : c (aDelta x) i j l b-c (aDelta y) i j l b = c (a x) i j l b-c (a y) i j l b.
    by rewrite /aDelta /elliptic_coefficient !elliptic_form_value_sub; ring.
  rewrite e0.
  by move: h; rewrite !eOne.
have [DA [hDA [_ hProd]]] := @mk2_6_11_fixed_coefficient_products R m k B hB hBM aDelta eps Lam (ltW he) hLam hAmp hLip0.
pose Product i j l b (f g : X -> R) := @hProd i j l b p omega f g hp1 (ltW hOmega) hVol.
pose Xq := @mk2_6_11_sobolev_space R m k B hB p omega hp1 (ltW hOmega) hVol.
pose Yq := @mk2_6_11_load_space R E k mu p hm (ltW hp1).
pose N1 := @mk2_6_11_sobolev_space_norm R m k B hB p omega hp1 (ltW hOmega) hVol.
pose N2 := @mk2_6_11_load_norm R E k mu p hm (ltW hp1).
pose S := @mk2_6_11_sobolev_subspace R m k B hB p omega hp1 (ltW hOmega) hVol.
pose val := @subspace_val R V S.
pose wnorm := @mk2_6_11_sobolev_representative_norm R m k B hB p omega hp1 (ltW hOmega) hVol.
pose S0 := @mk2_6_11_laplace_operator R m k B hB hBM p omega hp1 (ltW hOmega) hVol a DA Product.
pose P0 := @mk2_6_11_coefficient_difference_operator R m k B hB p omega hp1 (ltW hOmega) hVol a DA Product.
pose St s := @mk2_6_11_path_operator R m k B hB hBM p omega hp1 (ltW hOmega) hVol a DA Product s.
have hAff s : St s=S0+s*:P0 := @mk2_6_11_path_operator_affine R m k B hB hBM p omega hp1 (ltW hOmega) hVol a DA Product s.
pose Z0 := @mk2_6_11_value_coordinate_norm R m k B hB p omega hp1 (ltW hOmega) hVol.
pose Z1 := @mk2_6_11_gradient_coordinate_norm R m k B hB p omega hp1 (ltW hOmega) hVol.
pose Z2 := @mk2_6_11_hessian_coordinate_norm R m k B hB p omega hp1 (ltW hOmega) hVol.
have hSplit := @mk2_6_11_sobolev_coordinate_norm_split R m k B hB p omega hp1 (ltW hOmega) hVol.
have hNX := @mk2_6_11_sobolev_space_norm_laws R m k B hB p omega hp1 (ltW hOmega) hVol.
have hNY := @mk2_6_11_load_norm_laws R E k mu p hm (ltW hp1).
have hComp := @mk2_6_11_dirichlet_sobolev_space_complete R m k B hB hBM p omega hp1 (ltW hOmega) hVol.
pose density s w := @mk2_6_11_sobolev_density_hom R m k (At a s) (fun i j l b x => s*:DA i j l b x) (val w).
pose density0 w := @mk2_6_11_sobolev_density_hom R m k (fun _ => b0) (fun _ _ _ _ _ => 0) (val w).
pose hP0 w := @mk2_6_11_laplace_load_representative R m k B hB hBM p omega hp1 (ltW hOmega) hVol a DA Product (val w) (subspace_valP w).
pose hData s w := @mk2_6_11_path_load_representative R m k B hB hBM p omega hp1 (ltW hOmega) hVol a DA Product s (val w) (subspace_valP w).
pose wsL := @mk2_6_11_sobolev_representative_norm_laws R m k B hB p omega hp1 (ltW hOmega) hVol.
pose proj := @quotient_projection R _ (@gt_7_5_seminorm_kernel R _ wnorm wsL).
pose lc f (hf : P f) := @mk2_6_11_load_class R E k mu p hm (ltW hp1) f hf.
have hS0R w : S0 (proj w)=lc (density0 w) (hP0 w).
  rewrite /S0 /mk2_6_11_laplace_operator mk2_6_11_dirichlet_load_operatorE.
  exact: mk2_6_11_load_on_representativesE.
have hStR s z : St s z=lc (density s (repr z)) (hData s (repr z)).1.
  exact: (@mk2_6_11_path_operatorE R m k B hB hBM p omega hp1 (ltW hOmega) hVol a DA Product s z).
have eBase : At a 0 = (fun _ => b0).
  by apply: funext=> x; rewrite /mk2_6_11_path_coefficient scale0r addr0.
have eGrad : (fun i j l b x => 0*:DA i j l b x) = (fun _ _ _ _ _ => (0 : Hom X R^o)).
  do 5! apply: funext=> ?.
  exact: scale0r.
have hBase w phi : is_elliptic_system_test B phi -> exists s : R,
    is_elliptic_energy B (fun _ => b0) (D phi) (G (val w)) (-s) /\ Sub (fun x => dotY (phi x) (density0 w x)) s.
  move=> hPhi.
  have h := (hData 0 w).2 phi hPhi.
  by rewrite /density /density0 eBase eGrad in h.
have hSolve0 (f0 : F) : P f0 -> exists w : subspace_space S, wnorm w <= C1*N (fun x => NY (f0 x)) /\
    forall phi, is_elliptic_system_test B phi -> exists s : R,
      I (fun x => dotH (G (val w) x) (D phi x)) s /\ I (fun x => -dotY (f0 x) (phi x)) s.
  move=> hf0.
  have [v [hv [hVNorm hI]]] := hSolve _ hf0.
  pose w := @subspace_lift R V S v hv.
  have e0 : val w=v := @subspace_liftE R V S v hv.
  have hF0 := @gt_sobolev_gradient_length_lp R E k mu hm p (ltW hp1) f0 hf0.
  have hFNorm := @function_seminorm_nonnegative R E L N (@finite_total_scalar_lp_norm_laws R E mu hm p%:E) _ hF0.
  exists w; split.
  - change ((\sum_(j : J) N (val w j)) <= C1*N (fun x => NY (f0 x))).
    rewrite e0.
    apply: le_trans hVNorm _; apply: ler_wpM2r => //.
    by rewrite /C1 lerDr ler01.
  by rewrite e0.
have [hOnto hLap] := @mk2_6_11_initial_laplace_isomorphism R m k B hB hBB p omega hp hOmega hV
  (ltn0Sn n) hVol hp1 S0 density0 hP0 hS0R hBase C1 hSolve0.
pose C0 : R := k%:R * (m * m * k)%:R.
have hC0 : 0 <= C0 by rewrite /C0 mulr_ge0 ?ler0n.
have hBound z : N2 (S0 z) <= C0*N1 z.
  have hS0 : S0 z=lc (density0 (repr z)) (hP0 (repr z)).
    exact: (@mk2_6_11_laplace_operatorE R m k B hB hBM p omega hp1 (ltW hOmega) hVol a DA Product z).
  rewrite hS0.
  apply: le_trans (@mk2_6_11_laplace_load_forward_bound R m k B hB p omega hp1 (ltW hOmega) hVol z (hP0 (repr z))) _.
  have [hx0 [hx1 [hx2 e]]]:= hSplit z.
  change (C0*Z2 z <= C0*N1 z).
  apply: (@ler_wpM2l R C0 hC0).
  rewrite /N1 e addrC lerDl.
  exact: addr_ge0 hx0 hx1.
have hPert s z : 0 <= s <= 1 -> N2 (S0 z-(S0+s*:P0) z) <= C2*(eps*Z2 z+Lam*Z1 z).
  move=> hs.
  have hS0 : S0 z=lc (density0 (repr z)) (hP0 (repr z)).
    exact: (@mk2_6_11_laplace_operatorE R m k B hB hBM p omega hp1 (ltW hOmega) hVol a DA Product z).
  rewrite -(hAff s) hS0 hStR.
  have hOn := @measure_restrict_almost_everywhere_set R E Leb hm0 B.
  have hAE := @measure_almost_everywhere_mono R E mu hm B _ hNear hOn.
  exact: (@mk2_6_11_perturbation_of_sobolev_load_classes R m k B hB p omega hp1 (ltW hOmega) hVol a DA s eps Lam z
    (hP0 (repr z)) (hData s (repr z)).1 hs (ltW he) hLam hAE hDA).
have hConvert g (s : R) := @restricted_integral_zero_extension_iff R E Leb hm0 B (real_total_integrand g) s%:E hBM.
have hGrad s z : 0 <= s <= 1 -> Z1 z <= C3*N2 ((S0+s*:P0) z).
  move=> hs.
  pose v := val (repr z).
  pose f0 := density s (repr z).
  have [hv [hw _]] := @mk2_6_11_sobolev_jet_properties R m k B hB p v (subspace_valP (repr z)).
  have [phi [a0 [a1 [hTests [_ [hError [_ hLim]]]]]]] := @mk2_6_11_quadratic_compact_tests_of_trace R m k B hB hBM p omega
    hp (ltW hOmega) hVol (@mk2_6_11_sobolev_value R m k v) (G v) hv hw.
  have [hFL _] := @mk2_6_11_hilbert_gradient_norm_from_coordinates R m k mu hm p (ltW hp1) (G v)
    (fun q : J1 => (hw q.1 q.2).1).
  have [K0 [hK0 hQuad]] := @mk2_6_11_quadratic_moment_bound R E mu hm p omega hp (ltW hOmega) hVol.
  have [b [hb _]] := @hQuad _ hFL (fun x => inner_norm_nonnegative hH (G v x)).
  have hM := @giusti_10_61_euclidean_gradient_measurable R E m k mu hm (G v : E -> HT)
    (fun q : J1 => (hw q.1 q.2).1.2.1).
  have hNear0 x : B x -> (op (b0-At a s x)%R <= epsG%:E)%E.
    move=> hx; apply: le_trans (@mk2_6_11_path_close_to_laplace a s x eps hs (ltW he) (hNear x hx)) _.
    by rewrite lee_fin.
  have hSigned theta : is_elliptic_system_test B theta -> exists c : R,
      I (fun x => elliptic_form_value (At a s x) (G v x) (D theta x)) (-c) /\ I (fun x => dotY (f0 x) (theta x)) c.
    move=> hPhi.
    have [c [hc hd]] := (hData s (repr z)).2 theta hPhi.
    exists c; split.
    + have hEq : (fun x : E => elliptic_form_value (At a s x) (D theta x) (G v x)) =
          fun x => elliptic_form_value (At a s x) (G v x) (D theta x).
        by apply: funext=> x; rewrite /elliptic_form_value sform2_symmetric.
      rewrite -hEq; exact: (hConvert _ _).2 hc.
    have hEq : (fun x : E => dotY (f0 x) (theta x))=fun x => dotY (theta x) (f0 x).
      by apply: funext=> x; rewrite (inner_symmetric hY).
    rewrite hEq; exact: (hConvert _ _).2 hd.
  have hGrad0 := @hGradient (At a s) (G v) f0 b phi a1 hNear0 (hBorel s) hM hb hFL
    (hData s (repr z)).1 hTests hError hLim hSigned.
  have hGN (j : J1) : N (fun x => G v x (e j.1) j.2) <= N (fun x => NH (G v x)).
    apply: (@finite_total_scalar_lp_norm_order R E mu hm p%:E _ _ (hw j.1 j.2).1 hFL)=> x.
    rewrite (ger0_norm (inner_norm_nonnegative hH _)).
    exact: hom_entry_le_norm.
  have hGN1 : Z1 z <= (m * k)%:R*N (fun x => NH (G v x)).
    rewrite /Z1 /mk2_6_11_gradient_coordinate_norm.
    have hE : (\sum_(q : J1) N (fun x => NH (G v x)))=(m * k)%:R*N (fun x => NH (G v x)).
      by rewrite sumr_const card_prod !card_ord mulr_natl.
    rewrite -hE; apply: ler_sum=> [[i j]] _.
    have e0 : (fun x => G v x (e i) j)=v (inr (inl (i,j))).
      by apply: funext=> x; rewrite mk2_6_11_sobolev_gradient_entry.
    change (N (v (inr (inl (i,j)))) <= N (fun x => NH (G v x))).
    rewrite -e0; exact: (hGN (i,j)).
  rewrite -(hAff s) hStR /N2 /lc mk2_6_11_load_normE /C3 -mulrA.
  exact: le_trans hGN1 (ler_wpM2l (ler0n R (m * k)%N) hGrad0).
have [J0 [hJ0 [_ hV0]]] := @mk2_6_11_dirichlet_continuation_from_estimates R Xq Yq N1 N2 hNX hNY hComp
  S0 P0 Z0 Z1 Z2 C1 C2 C3 eps Lam C0 (ltW h1) h2 h3 (ltW he) hLam hC0
  hSmall hSplit hOnto hBound hLap hPert hGrad t ht.
pose qf := lc f hf.
pose z := J0 qf.
pose w := repr z.
pose v := val w.
have hEqual : St t z=qf by rewrite hAff; exact: hJ0 qf.
have hAE : measure_almost_everywhere mu [set x : E | density t w x=f x].
  apply: (@mk2_6_11_load_class_eq R E k mu p hm (ltW hp1) _ _ (hData t w).1 hf).1.
  exact: (eq_trans (esym (hStR t z)) hEqual).
exists v; split; first exact: subspace_valP w.
split.
- have hN0 : N1 z=wnorm w.
    rewrite /N1 -{1}(quotient_projection_surjective z).
    exact: gt_7_5_quotient_norm_projection.
  by move: (hV0 qf); rewrite -/z hN0 /N2 /qf /lc mk2_6_11_load_normE.
move=> phi hPhi.
have [c [hc hd]] := (hData t w).2 phi hPhi.
exists c; split=> //.
apply: (hConvert _ _).1.
apply: (@measure_integral_almost_equal R E mu hm _ _ _ ((hConvert _ _).2 hd)).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> x hx.
change (density t w x=f x) in hx.
exists ((dotY (phi x) (f x))%:E); split.
- apply/real_total_integrand_graph.
  change ((dotY (phi x) (density t w x))%:E = (dotY (phi x) (f x))%:E).
  by rewrite hx.
by apply/real_total_integrand_graph.
Qed.
End DirichletActualContinuation.
