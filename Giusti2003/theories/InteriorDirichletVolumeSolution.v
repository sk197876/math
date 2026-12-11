(** Giusti (2003), section 10.2, (10.32)–(10.35).
    The zero-trace comparison on a full ball has the radius
    factors from Poincaré in its gradient and value estimates.
    The pure volume case is used in the Hessian comparison. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner FiniteCoordinates FieldCoordinateFunctional EuclideanCoordinateMetric InnerProductUP
  InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric Hom Bilinear
  NormDifferentialUP NormOpenDomainLaws FiniteNormMetricPolish HomCompositionDeterminant
  EuclideanLebesgueDimensions EuclideanBallVolume CoveringFamilyUP MetricClosedBalls TopologicalBorel
  RealPower RealPowerNaturalHausdorff RealPowerSuccessor
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness LatticeL1ApproximationLaws
  PartialFunctionBasic MeasurableFunctionUP MeasurableTotalBasic SummableRealFunctionUP ExtendedRealOrderLimit
  SymmetricForms EllipticSystemForms EllipticLegendreSufficiency CurrentMapDifferential
  EllipticTestExtension MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasureIntegralAlmostEquality
  AdmissibleDeformationRectifiableRestriction TotalScalarLpUP TotalScalarLpClosure.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import BoundaryGradientCoordinateLtwo DirichletPhysicalConstantSolution DirichletRestrictedApproximation
  BoundaryScalarProjectionMoment.
From Giusti2003 Require Import DirichletPhysicalPoincareLimit.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorDirichletVolumeSolution.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B z r := [set x : E | NX (x-z)<r].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation D W f := (@current_map_differential R m k W f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation e := (@coordinate_basis R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variables (A : S_m H R^o 2) (c : R).
Hypotheses (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A).
Local Notation hBall z r := (@norm_open_ball_domain_interior R X NX (inner_norm_real_norm hX) z r).
Local Notation wd z r u F i j := (@has_weak_derivative R m (B z r) (hBall z r) 1%N
  (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (e i) j)).


Theorem giusti_10_33_ball_dirichlet_solution (z : E) r :
  0 < r -> let U := B z r in
  forall (f : X -> H) (g : X -> Y) f0 g0, MH U f f0 -> MY U g g0 ->
  exists (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y) p b (a_j b_j : nat -> R),
    MY U u p /\ MH U F b /\ (forall i j, wd z r u F i j) /\
    (forall phi, is_elliptic_system_test U phi -> exists s : R,
      I U (fun x => a (F x) (D U phi x)) s /\
      I U (fun x => dotH (f x) (D U phi x)+dotY (g x) (phi x)) s) /\
    p <= r^+2*b /\ b <= (2*(c^-1)^+2)*(f0+r^+2*g0) /\
    (forall j, is_elliptic_system_test U (theta j)) /\
    (forall j, MY U (fun x => theta j x-u x) (a_j j)) /\
    (forall j, MH U (fun x => D U (theta j) x-F x) (b_j j)) /\ Lim a_j /\ Lim b_j.
Proof.
move=> hr U f g f0 g0 hf hg.
pose hU := hBall z r.
have hB : borel_set U.
  have eU : U = [set x : E | mdist z x < r].
    apply/seteqP; split=> x; by rewrite /= (metric_sym z x) inner_metric_distanceE.
  rewrite eU; apply: open_borel_set.
  exact: (@metric_open_ball_open R E z r).
pose mass := omega*r^+m.
have hVol : Leb U = mass%:E.
  have eU : U = [set x : E | `|x-z| < r].
    apply/seteqP; split=> x; by rewrite /= inner_norm_topologyE.
  by rewrite eU /mass euclidean_ball_measure.
have hOm := (@euclidean_unit_ball_volumeE R m).2.
have hMass : 0 < mass := mulr_gt0 hOm (exprn_gt0 m hr).
have hScale : real_power (mass/omega) (m%:R)^-1 = r.
  rewrite /mass mulrAC mulfV ?gt_eqF // mul1r.
  rewrite -(@real_power_natural_exponent R r m (ltW hr)) real_power_positive_iterate ?ltW // ?invr_gt0 ?ltr0n //.
  by rewrite divff ?pnatr_eq0 // real_power_one_exponent ?ltW.
have hStrong := @elliptic_legendre_hadamard_sufficiency R m k A c hc hRank.
have hG j : total_scalar_lp (mu U) (2:R)%:E (fun x => g x j).
  pose p := @field_coordinate_functional R k j.
  have [d [_ [_ hP]]] := @giusti_10_3_scalar_projection_square R E Y dotY hY
    (mu U) (hm U) p (hom_linear p) (@euclidean_coordinate_norm_bound R k j) g g0 hg.1 hg.2.
  exact: hP.
have hF (ij : ('I_m * 'I_k)%type) : total_scalar_lp (mu U) (2:R)%:E
    (fun x => f x (e ij.1) ij.2).
  exact: (@giusti_10_26_gradient_coordinate_ltwo R m k E (mu U) (hm U) f f0 hf.1 hf.2 ij.1 ij.2).
have hs := @giusti_10_32_physical_constant_solution R m k U hU A c hc hStrong
  f g hF hG mass (ltn0Sn n) hMass hVol hB.
destruct hs as (u & F & theta & hu & hF0 & [p hp] & hGrad & hEq & [b [fz [gz [hb [hf0 [hgz hCap]]]]]] &
  ht & [a_j [b_j [hAj [hBj [hLA hLB]]]]]).
have hSepV := @finite_norm_metric_separable R Y NY (inner_norm_real_norm hY) k
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSepH := @finite_norm_metric_separable R H NH (inner_norm_real_norm hH) _ _ hBasis.
have hP := @giusti_10_33_physical_poincare_at_limit R m k hSepV hSepH U hU hB mass
  (ltn0Sn n) hMass hVol u F theta p b a_j b_j (conj hu hp) (conj hF0 hb) ht hAj hBj hLA hLB.
rewrite hScale in hP hCap.
exists u,F,theta,p,b,a_j,b_j; split; first exact (conj hu hp).
split; first exact (conj hF0 hb).
split; first by move=> i j; exact: (hGrad (i,j)).
split.
- move=> phi hPhi.
  have [s [hs hV]] := hEq phi hPhi.
  have [hOn _] := @elliptic_test_restricted_gradient R m k U phi hPhi.
  exists s; split.
  + apply: (@measure_integral_almost_equal R E (mu U) (hm U) _ _ _ hs).
    apply: (@measure_almost_everywhere_mono R E (mu U) (hm U) _ _ _
      (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
    exists (a (F x) (D U phi x))%:E.
    by rewrite !real_total_integrand_graph (@hOn x hx).
  apply: (@measure_integral_almost_equal R E (mu U) (hm U) _ _ _ hV).
  apply: (@measure_almost_everywhere_mono R E (mu U) (hm U) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb U))=> x hx.
  exists (dotH (f x) (D U phi x)+dotY (g x) (phi x))%:E.
  by rewrite !real_total_integrand_graph (@hOn x hx).
split; first exact hP.
split.
- have ef := EFin_inj (measure_integral_unique hf0 hf.2).
  have eg := EFin_inj (measure_integral_unique hgz hg.2).
  by rewrite ef eg in hCap.
split; first exact ht.
split; first exact hAj.
split; last by split.
move=> j; exact: (@giusti_10_61_restricted_gradient_approximation R m k U (theta j) F (b_j j)
  (ht j) (hBj j).1 (hBj j).2).
Qed.

Corollary giusti_10_33_ball_volume_solution (z : E) r :
  0 < r -> let U := B z r in
  forall (g : X -> Y) g0, MY U g g0 ->
  exists (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y) p b (a_j b_j : nat -> R),
    MY U u p /\ MH U F b /\ (forall i j, wd z r u F i j) /\
    (forall phi, is_elliptic_system_test U phi -> exists s : R,
      I U (fun x => a (F x) (D U phi x)) s /\ I U (fun x => dotY (g x) (phi x)) s) /\
    p <= r^+2*b /\ b <= (2*(c^-1)^+2)*r^+2*g0 /\
    (forall j, is_elliptic_system_test U (theta j)) /\
    (forall j, MY U (fun x => theta j x-u x) (a_j j)) /\
    (forall j, MH U (fun x => D U (theta j) x-F x) (b_j j)) /\ Lim a_j /\ Lim b_j.
Proof.
move=> hr U g g0 hg.
have hf : MH U (fun _ => 0) 0.
  split.
  - exact: (@measurable_total_constant R E HT (mu U) (hm U) 0).
  have e0 : (fun _ : E => (NH 0)^+2) = fun _ : E => (0:R).
    by apply: funext=> x; rewrite inner_norm0 expr0n.
  by rewrite e0; exact: real_total_zero_integral (hm U).
have [u [F [theta [p [b [a_j [b_j [hu [hF [hG [hW [hP [hB hAp]]]]]]]]]]]]] :=
  @giusti_10_33_ball_dirichlet_solution z r hr (fun _ => 0) g 0 g0 hf hg.
exists u,F,theta,p,b,a_j,b_j; split; first exact hu.
split; first exact hF.
split; first exact hG.
split.
- move=> phi hPhi.
  have [s [hs hV]] := hW phi hPhi.
  exists s; split; first exact hs.
  apply: (measure_integral_graph_equivalent _ hV)=> x w.
  by rewrite !real_total_integrand_graph (bil0l (inner_bilinear hH)) add0r.
split; first exact hP.
split; last exact hAp.
by rewrite add0r mulrA in hB.
Qed.
End InteriorDirichletVolumeSolution.
