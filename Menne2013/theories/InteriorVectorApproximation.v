(** Menne (2013), first reduction in Theorem 3.4, p. 723.
    Assemble the scalar classical approximants with their actual
    values, weak gradient, and quadratic approximation errors. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanBallVolume EuclideanHomInnerCharts EuclideanRankOneInner FiniteCoordinates Hom
  HomCompositionDeterminant HilbertFormCompactness InnerProductUP ClassOneWeakHarmonic InnerNorm InnerMetric InnerNormedTopology
  NormMetric RealNormUP MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  FiniteMeasureBoundedNorm EllipticFiniteTestIntegrals EllipticL2 MeasurableNormSuperlevels
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableTotalBasic TotalScalarMeasurability
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP PartialFunctionBasic
  SummableRealFunctionUP RealPower FunctionLatticeUP MeasureLpAlmostEquality.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevClassicalGradient
  PotentialMorreyMollification PotentialLpHolder.
From Giusti2003 Require Import DirichletGradientAssembly DirichletEuclideanMeasurability
  BoundaryCoordinateSquareMoment BoundaryTangentialGradientMoment.
From Menne2013 Require Import InteriorScalarApproximation InteriorClassicalVectorAssembly.
From Federer Require Import NormClassOneUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorVectorApproximation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation HN := (real_norm_metric_space GH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation J := [the finType of ('I_m * 'I_k)%type].
Variable a : T.
Local Notation B r := [set x : T | NX (x-a) < r].
Local Notation hB r := (@gt_ball_norm_domain_interior R m a r).
Local Notation mu r := (measure_restrict Leb (B r)).
Local Notation hm r := (measure_restrict_is_measure hLeb (B r)).
Local Notation L r t := (total_scalar_lp (mu r) t%:E).
Local Notation L2 r := (total_scalar_lp (mu r) (2:R)%:E).
Local Notation N2 r := (finite_total_scalar_lp_norm (mu r) (2:R)%:E).
Local Notation MY r f := (is_measure_measurable_function (mu r) (partial_function_total (f : T -> YT))).
Local Notation MH r f := (is_measure_measurable_function (mu r) (partial_function_total (f : T -> HT))).
Local Notation I r F b := (is_measure_integral (mu r) (real_total_integrand F) b%:E).
Local Notation SqY f := (fun x : T => (NY (f x))^+2).
Local Notation SqH F := (fun x : T => (NH (F x))^+2).
Local Notation Len F := (fun x : T => NH (F x)).
Local Notation entry F q := (F (ex q.1) q.2).
Local Notation G P x := (@gt_classical_gradient R m P x).

Lemma menne_3_4_gradient_length_measurable r (F : X -> H) :
  MH r F -> is_measure_measurable_function (mu r) (total_scalar_function (Len F)).
Proof.
move=> hF.
have hM := @elliptic_inner_norm_measurable R T (mu r) H (@euclidean_hom_inner_product R m k)
  hH _ (hm r) hF.
have h := @measurable_norm_function R T H NH GH (mu r) (hm r) (partial_function_total (F : T -> HN)) hM.
apply: (@real_total_scalar_measurable R T (mu r) (hm r)).
apply: (measurable_function_graph_equivalent _ h)=> x z.
change ((exists v : HN, F x=v /\ NH v=z) <-> NH (F x)=z).
by split; [move=> [v [<- hv]]|move=> e; exists (F x : HN)].
Qed.

Local Lemma measurable_bounded_gradient_lp s p (P : X -> H) M :
  0 < s -> 1 <= p -> 0 <= M -> MH s P -> (forall x, B s x -> NH (P x) <= M) -> L s p (Len P).
Proof.
move=> hs hp hM hP hBound.
pose mass := @euclidean_unit_ball_volume R m*s^+m.
have hMass0 : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hs)).
have hMass : mu s setT=mass%:E.
  rewrite /measure_restrict setIT.
  have e : B s = [set x : T | `|x-a| < s] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have hC := @finite_measure_constant_integral R T (mu s) (hm s) mass (real_power M p) hMass.
have hC0 : I s (fun _ => real_power `|M| p) (real_power M p*mass).
  rewrite (ger0_norm hM).
  by apply: (measure_integral_graph_equivalent _ hC)=> x z; rewrite real_total_integrand_graph.
have [hLP _] := @gt_scalar_lp_of_power R T (mu s) (hm s) p (fun _ => M) _ hp
  (mulr_ge0 (real_power_nonnegative _ _) hMass0)
  (@measurable_total_constant R T (real_norm_metric_space (@scalar_absolute_value_norm R)) (mu s) (hm s) M) hC0.
have hDom : measure_almost_everywhere (mu s) [set x : T | NH (P x) <= M].
  apply: (@measure_almost_everywhere_mono R T (mu s) (hm s) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb (B s))).
  exact hBound.
pose g x := Num.min (Len P x) M.
have hGF := @menne_3_4_gradient_length_measurable s P hP.
have hG : is_measure_measurable_function (mu s) (total_scalar_function g) :=
  function_lattice_minimum (@total_scalar_measurable_lattice R T (mu s) (hm s)) hGF hLP.2.1.
have hL : L s p g.
  apply: (@total_scalar_lp_domination R T (mu s) (hm s) p%:E _ _ hLP hG)=> x.
  have h0 := inner_norm_nonnegative hH (P x).
  by rewrite !ger0_norm ?/g ?le_min ?hM ?h0 // ge_min lexx orbT.
have hEq : measure_almost_equal (mu s) (total_scalar_function g) (total_scalar_function (Len P)).
  apply: (@measure_almost_everywhere_mono R T (mu s) (hm s) _ _ _ hDom)=> x hx.
  exists (Len P x); split=> //.
  by change (g x=Len P x); rewrite /g min_l.
have hLp := (@total_scalar_lp_finite_equivalence R T (mu s) (hm s) p g).1 hL.
exact: ((@total_scalar_lp_finite_equivalence R T (mu s) (hm s) p (Len P)).2
  (@measure_lp_function_almost_equal R T R^o (fun t : R^o => `|t|) (@scalar_absolute_value_norm R)
    (mu s) (hm s) p _ _ hLp hEq)).
Qed.

Local Lemma quadratic_length_moment r (P : X -> H) :
  (forall q : J, L2 r (fun x => entry (P x) q)) ->
  I r (SqH P) (\sum_(q : J) (N2 r (fun x => entry (P x) q))^+2).
Proof.
move=> hP.
have hI q := (@giusti_10_3_scalar_lp_quadratic_moment R T (mu r) (hm r) _ (hP q)).1.
have hSum := @elliptic_finite_test_integrals_sum R T (mu r) (hm r) J _ _ hI.
have e : SqH P = (fun x => \sum_(q : J) (entry (P x) q)^+2).
  by apply: funext=> x; rewrite elliptic_hom_norm_square pair_bigA.
by rewrite e.
Qed.

Theorem menne_3_4_vector_interior_classical_approximation (s r tol p : R) (u : X -> Y) (F : X -> H) :
  (0 < m)%N -> 0 < s -> s < r -> 0 < tol -> 1 <= p ->
  (forall j, L2 r (fun x => u x j)) ->
  (forall i j, L2 r (fun x => F x (ex i) j) /\
    has_weak_derivative (hB r) (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (ex i) j)) ->
  exists (v : X -> Y) (P : X -> H) b c t,
    is_norm_class_one_field NX NY (B s) v P /\
    (forall j, L2 s (fun x => v x j)) /\
    (forall i j, has_weak_derivative (hB s) (gt_one_coordinate_multiindex i)
      (fun x => v x j) (fun x => P x (ex i) j)) /\
    MH s P /\ L s p (Len P) /\ I s (SqH P) b /\
    MH s (fun x => F x-P x) /\ I s (SqH (fun x => F x-P x)) c /\ c <= k%:R*tol^+2 /\
    MY s (fun x => v x-u x) /\ I s (SqY (fun x => v x-u x)) t /\ t <= k%:R*tol^+2.
Proof.
move=> hm0 hs hsr htol hp hu hWeak.
pose Good j (A : (X -> R) * (X -> Hom X R^o)) :=
    is_norm_class_one_field NX (fun z : R^o => `|z|) (B s) A.1 A.2 /\
    L2 s A.1 /\
    (forall i, L2 s (fun x => A.2 x (ex i)) /\
      has_weak_derivative (hB s) (gt_one_coordinate_multiindex i) A.1 (fun x => A.2 x (ex i))) /\
    (forall i, exists M, 0 < M /\ forall x, B s x -> `|A.2 x (ex i)| <= M) /\
    L2 s (fun x => A.1 x-u x j) /\ N2 s (fun x => A.1 x-u x j) < tol /\
    L2 s (fun x => NX (G A.2 x-[ffun i => F x (ex i) j])) /\
    N2 s (fun x => NX (G A.2 x-[ffun i => F x (ex i) j])) < tol.
have hApprox j : exists A0, Good j A0.
  have [v [P h]] := @menne_3_4_scalar_interior_classical_approximation R m a s r tol (fun x => u x j)
    (fun i x => F x (ex i) j) hm0 hs hsr htol (hu j) (fun i => hWeak i j).
  by exists (v,P).
have [A0 hData0] := @boolp.choice 'I_k _ Good hApprox.
have hData j := (hData0 j).2.
pose v0 j := (A0 j).1.
pose P0 j := (A0 j).2.
pose v x : Y := [ffun j => v0 j x].
pose P x := @giusti_10_61_assemble_gradient R m k (fun i j => P0 j x (ex i)).
have eV j : (fun x => v x j) = v0 j by apply: funext=> x; rewrite /v ffunE.
have eP i j : (fun x => P x (ex i) j) = (fun x => P0 j x (ex i)).
  by apply: funext=> x; rewrite /P giusti_10_61_assembled_gradientE.
have hPV q : L2 s (fun x => entry (P x) q).
  case: q=> i j; by rewrite (eP i j); exact: ((hData j).2.1 i).1.
have hMP := @giusti_10_61_euclidean_gradient_measurable R T m k (mu s) (hm s) P (fun q => (hPV q).2.1).
have hCapRaw (q : J) : exists M, 0 < M /\ forall x, B s x -> `|entry (P x) q| <= M.
  case: q=> i j.
  have [M [hM hBnd]] := (hData j).2.2.1 i.
  exists M; split; first exact hM.
  move=> x hx.
  by rewrite /= (congr1 (fun f : X -> R^o => f x) (eP i j)); exact: hBnd.
have [C hC] := @boolp.choice J R
  (fun q c => 0 < c /\ forall x, B s x -> `|entry (P x) q| <= c) hCapRaw.
pose cap := Num.sqrt (\sum_(q : J) (C q)^+2).
have hCS : 0 <= \sum_(q : J) (C q)^+2 by apply: sumr_ge0=> i _; exact: sqr_ge0 _.
have hCap x : B s x -> NH (P x) <= cap.
  move=> hx; rewrite -(ler_sqr (inner_norm_nonnegative hH _) (sqrtr_ge0 _))
    (sqr_sqrtr hCS) elliptic_hom_norm_square pair_bigA.
  apply: ler_sum=> -[i j] _ /=.
  have hBnd := (hC (i,j)).2 x hx.
  have hSq : `|P x (ex i) j|^+2 <= (C (i,j))^+2.
    by rewrite (ler_sqr (normr_ge0 _) (ltW (hC (i,j)).1)).
  by rewrite -normrX (ger0_norm (sqr_ge0 _)) in hSq.
have hPp := measurable_bounded_gradient_lp hs hp (sqrtr_ge0 _) hMP hCap.
have hD j := (hData j).2.2.2.
pose Rg j x := NX (G (P0 j) x-[ffun i => F x (ex i) j]).
pose Rv j x := v0 j x-u x j.
have hRg j : L2 s (Rg j) := (hD j).2.2.1.
have hRv j : L2 s (Rv j) := (hD j).1.
have hgBound j : (N2 s (Rg j))^+2 <= tol^+2.
  have h0 := @function_seminorm_nonnegative R T _ _ (@finite_total_scalar_lp_norm_laws R T (mu s) (hm s) 2%:E) _ (hRg j).
  by rewrite (ler_sqr h0 (ltW htol)); exact: ltW (hD j).2.2.2.
have hvBound j : (N2 s (Rv j))^+2 <= tol^+2.
  have h0 := @function_seminorm_nonnegative R T _ _ (@finite_total_scalar_lp_norm_laws R T (mu s) (hm s) 2%:E) _ (hRv j).
  by rewrite (ler_sqr h0 (ltW htol)); exact: ltW (hD j).2.1.
have hErrGrad q : L2 s (fun x => entry (F x-P x) q).
  case: q=> i j.
  have e : (fun x => entry (F x-P x) (i,j))=(fun x => F x (ex i) j-P0 j x (ex i)).
    apply: funext=> x.
    change ((F x-P x) (ex i) j=F x (ex i) j-P0 j x (ex i)).
    have eH : (F x-P x) (ex i)=F x (ex i)-P x (ex i).
      by rewrite -[-P x]scaleN1r hom_addE hom_scaleE scaleN1r.
    by rewrite eH !ffunE /P giusti_10_61_assembled_gradientE.
  rewrite e; apply: (@total_scalar_lp_subtract R T (mu s) (hm s)).
  - exact: (@gt_ball_lp_restriction R m a 2 s r _ (ler1n R 2) (ltW hsr) (hWeak i j).1).1.
  exact: ((hData j).2.1 i).1.
have hMerr := @giusti_10_61_euclidean_gradient_measurable R T m k (mu s) (hm s)
  (fun x => F x-P x) (fun q => (hErrGrad q).2.1).
have hGsum := @elliptic_finite_test_integrals_sum R T (mu s) (hm s) 'I_k
  (fun j x => (Rg j x)^+2) (fun j => (N2 s (Rg j))^+2)
  (fun j => (@giusti_10_3_scalar_lp_quadratic_moment R T (mu s) (hm s) _ (hRg j)).1).
have eG : SqH (fun x => F x-P x) = (fun x => \sum_j (Rg j x)^+2).
  apply: funext=> x.
  have e : (\sum_(i < m) \sum_(j < k) (F x (ex i) j-P0 j x (ex i))^+2) =
      (\sum_(q : 'I_m * 'I_k) (F x (ex q.1) q.2-P0 q.2 x (ex q.1))^+2).
    by rewrite pair_bigA.
  rewrite /P giusti_10_61_gradient_difference_square -e exchange_big.
  apply: eq_bigr=> j _.
  rewrite /Rg inner_norm_sqr /euclidean_inner_product.
  apply: eq_bigr=> i _.
  rewrite /gt_classical_gradient !ffunE -expr2.
  ring.
have eU : SqY (fun x => v x-u x) = (fun x => (NY ([ffun j => Rv j x] : Y))^+2).
  by apply: funext=> x; congr ((NY _)^+2); apply/ffunP=> j; rewrite /v /Rv !ffunE.
have hUsum := @giusti_10_3_coordinate_lp_square_moment R T k (mu s) (hm s) Rv hRv.
have hMVal : MY s (fun x => v x-u x).
  apply: (@giusti_10_61_euclidean_value_measurable R T k (mu s) (hm s)).
  move=> j.
  have e : (fun x => (v x-u x) j)=Rv j by apply: funext=> x; rewrite /v /Rv !ffunE.
  by rewrite e; exact: (hRv j).2.1.
have hCapSum (c : 'I_k -> R) : (forall j, c j <= tol^+2) -> \sum_j c j <= k%:R*tol^+2.
  move=> h.
  have hSum : (\sum_j c j) <= \sum_(j < k) (tol^+2:R).
    by apply: ler_sum=> j _.
  rewrite sumr_const card_ord -mulr_natr in hSum.
  by rewrite [k%:R*tol^+2]mulrC.
exists v,P,(\sum_(q : J) (N2 s (fun x => entry (P x) q))^+2),
  (\sum_j (N2 s (Rg j))^+2),(\sum_j (N2 s (Rv j))^+2).
split.
- exact: (@menne_3_4_classical_approximation_assembled_gradient R m k (B s) (hB s)
    v0 P0 (fun j => (hData0 j).1)).
split; first by move=> j; rewrite eV; exact: (hData j).1.
split; first by move=> i j; rewrite eV eP; exact: ((hData j).2.1 i).2.
split; first exact hMP.
split; first exact hPp.
split; first exact: quadratic_length_moment hPV.
split; first exact hMerr.
split; first by rewrite eG; exact hGsum.
split; first exact: hCapSum _ hgBound.
split; first exact hMVal.
split; first by rewrite eU; exact hUsum.
exact: hCapSum _ hvBound.
Qed.
Theorem menne_3_4_vector_interior_approximation (s r tol p : R) (u : X -> Y) (F : X -> H) :
  (0 < m)%N -> 0 < s -> s < r -> 0 < tol -> 1 <= p ->
  (forall j, L2 r (fun x => u x j)) ->
  (forall i j, L2 r (fun x => F x (ex i) j) /\
    has_weak_derivative (hB r) (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (ex i) j)) ->
  exists (v : X -> Y) (P : X -> H) b c t,
    (forall j, L2 s (fun x => v x j)) /\
    (forall i j, has_weak_derivative (hB s) (gt_one_coordinate_multiindex i)
      (fun x => v x j) (fun x => P x (ex i) j)) /\
    MH s P /\ L s p (Len P) /\ I s (SqH P) b /\
    MH s (fun x => F x-P x) /\ I s (SqH (fun x => F x-P x)) c /\ c <= k%:R*tol^+2 /\
    MY s (fun x => v x-u x) /\ I s (SqY (fun x => v x-u x)) t /\ t <= k%:R*tol^+2.
Proof.
move=> hm0 hs hsr hTol hp hu hWeak.
have [v [P [b [c [t h]]]]] := @menne_3_4_vector_interior_classical_approximation s r tol p u F hm0 hs hsr hTol hp hu hWeak.
by exists v,P,b,c,t; exact h.2.
Qed.
End InteriorVectorApproximation.
