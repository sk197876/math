(** Menne (2013), first reduction in Theorem 3.4, p. 723.
    Use Theorem 3.2 to correct an approximating gradient
    by a zero-trace solution of the original equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanRankOneInner FiniteCoordinates HomCompositionDeterminant Hom
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground BorelFunctionUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms FiniteNormMetricPolish
  EllipticTestExtension CurrentMapDifferential MeasurableTotalBasic MeasureIntegralAlmostEquality
  InnerProductUP InnerProductLaws InnerNormInequalities Bilinear BilinearNegation RealNormUP NormMetric
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  PartialExtendedOrderLoci RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryDivergenceCoefficientFlux BoundaryVolumeLoad
  BoundaryMeasurableScalarProduct BoundarySmoothTestMoments.
From Menne2013 Require Import BallNearIdentitySolution NearIdentityLoadNorm
  DirichletGradientCoordinateMoments.
From Menne2013 Require Import InteriorApproximationEnergy.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation PotentialMorreyMollification.
From Federer Require Import TotalScalarLpUP TotalScalarLpClosure EllipticL2 MeasureLpNorm
  EllipticInnerTwoForm SymmetricFormZero.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorApproximationCorrection.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).

Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation HN := (real_norm_metric_space hN).
Local Notation B a r := [set x : T | inner_norm hX (x-a) < r].
Local Notation hU a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation Meas W F := (is_measure_measurable_function (mu W) (partial_function_total (F : T -> HT))).
Local Notation I W F b := (is_measure_integral (mu W) (real_total_integrand F) b%:E).
Local Notation Sq F := (fun x : T => (N (F x))^+2).
Local Notation SqY v := (fun x : T => (NY (v x))^+2).
Local Notation Len F := (fun x : T => N (F x)).
Local Notation op := (@symmetric_operator_norm R H R^o N hN.1 (fun t : R^o => `|t|) 2).
Local Notation d W phi := (@current_map_differential R m k W phi).
Local Notation WE W coeff F phi := (fun x => elliptic_form_value (coeff x) (F x) (d W phi x)).
Local Notation flux := (@giusti_10_42_divergence_flux R m k).
Variable p : R.
Hypotheses (hp : 2 <= p) (hmP : m%:R < p).
Local Notation L W F := (total_scalar_lp (mu W) p%:E (Len F)).
Local Notation L2 W f := (total_scalar_lp (mu W) (2:R)%:E f).
Local Notation E F P := (fun x : X => F x-P x).

Local Lemma form_sub (A0 A1 : A) t : (A0-A1) t=A0 t-A1 t.
Proof. by rewrite -[-A1]scaleN1r sform_addE sform_scaleE scaleN1r. Qed.

Theorem menne_3_4_correct_approximation_on_ball :
  exists (A0 : A) (eps : R), (forall v w, elliptic_form_value A0 v w=dot v w) /\ 0 < eps /\
  forall (a : T) r (coeff : X -> A) (F P : X -> H) b c,
    0 < r ->
    (forall x, B a r x -> (op (A0-coeff x)%R <= eps%:E)%E) ->
    (forall v w, is_borel_function (fun x : T => (elliptic_form_value (coeff x) v w : RT))) ->
    Meas (B a r) P -> I (B a r) (Sq P) b -> L (B a r) P ->
    Meas (B a r) (E F P) -> I (B a r) (Sq (E F P)) c ->
    (forall phi, is_elliptic_system_test (B a r) phi -> I (B a r) (WE (B a r) coeff F phi) 0) ->
    exists (v : X -> Y) (G : X -> H) q t,
      (forall j, L2 (B a r) (fun x => v x j)) /\
      (forall i j, has_weak_derivative (hU a r) (gt_one_coordinate_multiindex i)
        (fun x => v x j) (fun x => G x (ex i) j)) /\
      Meas (B a r) G /\ L (B a r) G /\ I (B a r) (Sq G) q /\ I (B a r) (SqY v) t /\
      t <= r^+2*q /\ Num.sqrt q <= 4*Num.sqrt c /\
      forall phi, is_elliptic_system_test (B a r) phi ->
        I (B a r) (WE (B a r) coeff (fun x => P x+G x) phi) 0.
Proof.
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have [A0 [eps [K [hRef [/andP[he0 he1] [hK hSolve]]]]]] :=
  @menne_3_2_ball_sobolev_dirichlet_with_quadratic_data R n k p hp hmP.
have [A1 [hA1 hO1]] := @elliptic_inner_two_form_exists R H dot hH.
have eA1 : A0=A1.
  apply: sform_ext=> /tupleP [x t]; case/tupleP: t=> y t; rewrite (tuple0 t).
  change (elliptic_form_value A0 x y=elliptic_form_value A1 x y).
  by rewrite hRef hA1.
have hO0 : (op A0 <= 1%:E)%E by rewrite eA1.
exists A0,eps; split; first exact hRef.
split; first exact he0.
move=> a r coeff F P b c hr hClose hBorel hP hb hLp hE hc hEq.
pose W := B a r.
have hBound x : W x -> (op (coeff x) <= 2%:E)%E.
  move=> hx; apply/(symmetric_operator_norm_bound hN.1 (fun t : R^o => `|t|)).
  move=> t ht.
  have h0 := (symmetric_operator_norm_bound hN.1 (fun t : R^o => `|t|) A0 1).1 hO0 t ht.
  have hD := (symmetric_operator_norm_bound hN.1 (fun t : R^o => `|t|) (A0-coeff x) eps).1 (hClose x hx) t ht.
  rewrite form_sub in hD.
  have e : coeff x t=A0 t-(A0 t-coeff x t) by rewrite opprB addrCA subrr addr0.
  rewrite e; apply: le_trans (ler_normB _ _) _.
  have h := lerD h0 (le_trans hD he1).
  by apply: le_trans h _; lra.
have hCoercive x : W x -> forall z, (N z)^+2/2 <= elliptic_form_value (coeff x) z z.
  move=> hx z.
  have h := @elliptic_form_value_bound R H N hN (A0-coeff x) eps (hClose x hx) z z.
  have eA : elliptic_form_value (A0-coeff x) z z = dot z z-elliptic_form_value (coeff x) z z.
    by rewrite -hRef /elliptic_form_value form_sub.
  rewrite eA -(@inner_norm_sqr R H dot hH z) in h.
  have h1 := le_trans (ler_norm _) h.
  have h2 := le_trans h1 (ler_wpM2r (inner_norm_nonnegative hH z)
    (ler_wpM2r (inner_norm_nonnegative hH z) he1)).
  have e : (1/2)*N z*N z=(N z)^+2/2 by ring.
  rewrite e in h2.
  lra.
have hzM : Meas W (fun _ => 0) := @measurable_total_constant R T HT (mu W) (hm W) 0.
have hzL : L W (fun _ => 0).
  have e : Len (fun _ => 0) = (fun _ => 0) by apply: funext=> x; rewrite inner_norm0.
  by rewrite e; exact: (@total_scalar_lp_zero R T (mu W) (hm W) p%:E hp1).
have hNeg x : W x -> (op (0-coeff x)%R <= 2%:E)%E.
  move=> hx; apply/(symmetric_operator_norm_bound hN.1 (fun t : R^o => `|t|)).
  move=> t ht.
  have h := (symmetric_operator_norm_bound hN.1 (fun t : R^o => `|t|) (coeff x) 2).1 (hBound x hx) t ht.
  by rewrite form_sub sform_zeroE sub0r normrN.
have [hLoad [hLpLoad _]] := @menne_3_2_corrected_load_norm R n k W p 2 0 coeff P (fun _ => 0) b
  (ler0n R 2) hNeg hBorel hP hb hzM hLp hzL.
pose load x := -flux (coeff x) (P x).
have eLoad : (fun x => 0+flux (0-coeff x) (P x))=load.
  apply: funext=> x; rewrite add0r /load; apply/subr0_eq.
  apply: (@inner_left_separates R H dot hH)=> z.
  rewrite (bilBl (inner_bilinear hH)) (bilNl (inner_bilinear hH)) !giusti_10_42_divergence_flux_pairing.
  by rewrite /elliptic_form_value form_sub sform_zeroE sub0r subrr.
have eLen := congr1 (fun F0 : X -> H => Len F0) eLoad.
rewrite eLoad in hLoad.
rewrite eLen in hLpLoad.
have [v [G [hG [hGL [_ [hDV [hV [hData hGTest]]]]]]]] := hSolve a r hr coeff load hClose hBorel hLoad hLpLoad.
have [q [t [hq [ht [hTrace hApprox]]]]] := hData.
have [hStab hSol] := @menne_3_4_approximation_correction_energy R m k W coeff hBorel hBound hCoercive
  F P G q c hP hG hE hq hc hEq hGTest hApprox.
have hMN := @elliptic_inner_norm_measurable R T (mu W) H dot hH _ (hm W) hG.
have hN0 := @measure_lp_norm_nonnegative R T H N hN (mu W) p (partial_function_total (G : T -> HN))
  (hm W) hp1 hMN.
have hNf := le_lt_trans hGL (ltry _).
have hFin : measure_lp_norm (mu W) N p (partial_function_total (G : T -> HN)) \is a fin_num
  by rewrite ge0_fin_numE.
have [hLG _] := @menne_3_2_gradient_lp_coordinates R T m k (mu W) (hm W) G p _ hp1 hG (esym (fineK hFin)).
exists v,G,q,t; split; first exact hV.
split; first by move=> i j; exact: (hDV i j).2.
by split; [exact hG|split; [exact hLG|split; [exact hq|split; [exact ht|split]]]].
Qed.
End InteriorApproximationCorrection.
