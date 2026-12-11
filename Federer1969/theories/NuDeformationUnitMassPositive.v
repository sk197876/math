(** Federer (1969), 4.2.26, p. 431. At unit scale the actual
    modular deformation limits satisfy the four mass estimates
    of 4.2.9(2), pp. 406–407, with the original constant. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  IntegralCurrentClassesUP IntegralCurrentInclusions
  CubicalRetraction CubicalRetractionSymmetry
  AdmissibleDeformationUP DeformationTheoremWeight
  DeformationTheoremAdmissible DeformationTheoremDecomposition
  DeformationTheoremMass DeformationTheoremStatement
  DeformationTheoremTranslation
  FlatChainsModNuCongruence FlatChainsModNuMass ExtendedRealOrderLimit
  RealScalarOrderLimits RealFiniteOrderLimitSum RadonMeasureUP MeasureUP
  NuDeformationTranslationIntegral NuDeformationTranslationVariation
  NuDeformationUnitMassLimit NuDeformationUnitMassBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationUnitMassPositive.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation IF d := (@is_integral_flat_current R h2 n Full hFull d).
Local Notation M d := (@CurrentMass.value R h2 n d Full hFull).
Local Notation Mnu d := (@nu_mass R h2 n Full hFull nu d).
Local Notation Bd d := (@current_boundary R h2 n d Full hFull).
Local Notation Rep d :=
  (@is_integration_representable_current R h2 n d Full hFull).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation v := (@deformation_weight R n).
Local Notation Cube := (@cubical_unit_cube R n).
Local Notation push k a :=
  (@deformation_push R h2 n k k a k).
Local Notation step k a :=
  (@deformation_step R h2 n k k a k).
Local Notation chain k a :=
  (@deformation_chain R h2 n k a k).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation Var d := (@nu_deformation_variation R h2 n nu d).
Local Notation J d a hR :=
  (admissible_weight_integral (fun x => u d (x + a)) hR d).
Local Notation gamma := (@deformation_theorem_constant R n).
Local Notation nr := (n%:R : R).
Variable K : smooth_compact_set hNX Full.
Local Notation Limit d := (@nu_deformation_supported_rectifiable_limit
  R h2 n Full hFull nu d K).
Variable j : nat.
Variable a : X.
Variable T : C j.+1.
Variables (Rs : nat -> C j.+1) (Qs : nat -> C j).
Variables (P Q : C j.+1) (S : C j.+2).
Variable hRepR : forall i, Rep j.+1 (Rs i).
Variable hRepQ : forall i, Rep j (Qs i).
Local Notation PR := (fun i => push j.+1 a (Rs i) - step j a (Qs i)).
Local Notation BP := (fun i => push j a (Qs i)).
Local Notation BR := (fun i => chain j a (Qs i)).
Local Notation HR := (fun i => chain j.+1 a (Rs i)).
Local Notation WT := (W (Var j.+1 T) j.+1 a).
Local Notation WB := (W (Var j (Bd j T)) j a).
Local Notation WR i := (W (deformation_variation (hRepR i)) j.+1 a).
Local Notation WQ i := (W (deformation_variation (hRepQ i)) j a).
Local Notation MT := (Mnu j.+1 T).
Local Notation MB := (Mnu j (Bd j T)).
Hypothesis hj : (j < n)%N.
Hypothesis ha : Cube a.
Hypothesis hOrdR : forall i, is_admissible_current (v j.+1 a) (Rs i).
Hypothesis hOrdQ : forall i, is_admissible_current (v j a) (Qs i).
Hypothesis hP : Limit j.+1 P PR.
Hypothesis hBP : Limit j (Bd j P) BP.
Hypothesis hQ : Limit j.+1 Q BR.
Hypothesis hS : Limit j.+2 S HR.
Local Notation Bounds :=
  [ /\ (Mnu j.+1 P <= (gamma j.+1)%:E * (MT + MB))%E,
    (Mnu j (Bd j P) <= (gamma j.+1)%:E * MB)%E,
    (Mnu j.+1 Q <= (gamma j.+1)%:E * MB)%E &
    (Mnu j.+2 S <= (gamma j.+1)%:E * MT)%E ].

(** Source for [mass_from_weight_limits]: Federer 4.2.26, p. 431,
    pass the ordinary weighted inequality to the limit. *)
Local Lemma mass_from_weight_limits (cR cQ : nat -> R) (t b cT cB : R) :
  MT = t%:E -> MB = b%:E -> 0 <= t -> 0 <= b -> 0 <= cT ->
  cT <= 2 * nr ^+ j.+1 * t -> cB <= deformation_boundary_bound n j b ->
  (forall i, (J j.+1 a (hRepR i) <= (cR i)%:E)%E) ->
  (forall i, (J j a (hRepQ i) <= (cQ i)%:E)%E) ->
  extended_order_limit (fun i => (cR i)%:E) cT%:E ->
  extended_order_limit (fun i => (cQ i)%:E) cB%:E -> Bounds.
Proof.
move=> eT eB ht hb h0T hcT hcB hR hB hRL hQL.
have hn : (0 < n)%N := leq_ltn_trans (leq0n _) hj.
have hOrd i := @nu_deformation_positive_primary_mass_bounds R h2 n j a
  (Rs i) (Qs i) (hRepR i) (hRepQ i) (cR i) (cQ i)
  hj ha (hOrdR i) (hOrdQ i) (hR i) (hB i).
have hR1 := real_scalar_order_limit (nr ^+ j.+1) hRL.
have hQ1 := real_scalar_order_limit (nr ^+ j.+1) hQL.
have hBL := real_scalar_order_limit (nr ^+ j) hQL.
have hPL := real_finite_order_limit_sum hR1 hQ1.
have hQL' := real_scalar_order_limit ((n.+1 - j)%:R : R) hQ1.
have hS1 := real_scalar_order_limit (nr ^+ j.+2) hRL.
have hSL := real_scalar_order_limit ((n.+1 - j.+1)%:R : R) hS1.
have hPM := nu_deformation_supported_rectifiable_limit_mass hP
  (fun i => let: And4 h _ _ _ := hOrd i in h) hPL.
have hBPM := nu_deformation_supported_rectifiable_limit_mass hBP
  (fun i => let: And4 _ h _ _ := hOrd i in h) hBL.
have hQM := nu_deformation_supported_rectifiable_limit_mass hQ
  (fun i => let: And4 _ _ h _ := hOrd i in h) hQL'.
have hSM := nu_deformation_supported_rectifiable_limit_mass hS
  (fun i => let: And4 _ _ _ h := hOrd i in h) hSL.
have [_ hC1 hC2] := deformation_boundary_bound_le hn hj hb.
have hcB1 := le_trans hcB hC1.
have hcB2 := le_trans (ler_wpM2l (ler0n R (n.+1 - j)) hcB) hC2.
have [hConstP hConstB hConstQ hConstS] :=
  deformation_mass_constants hn hj ht hb h0T hcT hcB1 hcB2.
rewrite /deformation_theorem_constant eT eB -EFinD -!EFinM.
split.
- apply: le_trans hPM _; by rewrite lee_fin.
- apply: le_trans hBPM _; by rewrite lee_fin.
- apply: le_trans hQM _; by rewrite lee_fin.
apply: le_trans hSM _; by rewrite lee_fin.
Qed.

(** Source for [nu_deformation_positive_unit_mass]:
    the two weighted limits of the p. 429 approximants at the
    good translation give the four mass bounds in (4.2.9)^nu,
    Federer 4.2.26, p. 431. When j = 0, the boundary weight
    has exponent zero and the ordinary boundary mass limit
    gives the sharper coefficient required on p. 407. *)
Theorem nu_deformation_positive_unit_mass :
  IF j.+1 T -> (MT < +oo)%E -> (MB < +oo)%E ->
  (forall i, (WR i < +oo)%E) -> (forall i, (WQ i < +oo)%E) ->
  (WT < +oo)%E -> (WB < +oo)%E ->
  (WT <= (2 * 'C(n, j.+1))%:R%:E * MT)%E ->
  (WB <= (2 * 'C(n, j))%:R%:E * MB)%E ->
  extended_order_limit (fun i => WR i) WT ->
  extended_order_limit (fun i => WQ i) WB ->
  extended_order_limit (fun i => M j (Qs i)) MB ->
  Bounds.
Proof.
move=> hT hMT hMB hFR hFQ hFT hFB hWT hWB hLR hLQ hLB.
pose t := fine MT.
pose b := fine MB.
pose cT := fine WT.
pose cB := if j == 0%N then b else fine WB.
pose cR i := fine (WR i).
pose cQ i := if j == 0%N then fine (M j (Qs i)) else fine (WQ i).
have hB := nu_global_boundary_integral_flat hT.
have [hmT [hrT _]] := nu_deformation_variation_laws hT hMT.
have [hmB [hrB _]] := nu_deformation_variation_laws hB hMB.
have hWT0 := (nu_deformation_weighted_integral_laws j.+1 a hmT hrT).2.
have hWB0 := (nu_deformation_weighted_integral_laws j a hmB hrB).2.
have hMT0 := @nu_mass_ge0 R h2 n Full hFull nu j.+1 T.
have hMB0 := @nu_mass_ge0 R h2 n Full hFull nu j (Bd j T).
have hFin (x : \bar R) : (0 <= x)%E -> (x < +oo)%E ->
    x = (fine x)%:E.
  move=> hx hf; apply/esym/fineK; by rewrite ge0_fin_numE.
have eT := hFin _ hMT0 hMT.
have eB := hFin _ hMB0 hMB.
have eWT := hFin _ hWT0 hFT.
have eWB := hFin _ hWB0 hFB.
have hWeightE d (Y : C d) (hY : Rep d Y) :
    let w := W (deformation_variation hY) d a in
    (w < +oo)%E -> w = (fine w)%:E.
  move=> /= hF.
  have [hm hr] := deformation_variation_laws hY.
  exact: (hFin _ (nu_deformation_weighted_integral_laws d a hm hr).2 hF).
have eR i := hWeightE j.+1 (Rs i) (hRepR i) (hFR i).
have eQ i := hWeightE j (Qs i) (hRepQ i) (hFQ i).
have eMQ i : M j (Qs i) = (fine (M j (Qs i)))%:E.
  apply: hFin; first exact: current_mass_nonnegative.
  exact: (normal_current_flat_finite_mass
    (admissible_current_degree (hOrdQ i)).1).2.
have eRs : (fun i => WR i) = (fun i => (cR i)%:E) := funext eR.
have hRL : extended_order_limit (fun i => (cR i)%:E) cT%:E.
  by rewrite eRs eWT in hLR.
have hQL : extended_order_limit (fun i => (cQ i)%:E) cB%:E.
  rewrite /cQ /cB; case: ifP=> hj0.
    have eMs : (fun i => M j (Qs i)) =
        (fun i => (fine (M j (Qs i)))%:E) := funext eMQ.
    by rewrite eMs eB in hLB.
  have eQs : (fun i => WQ i) = (fun i => (fine (WQ i))%:E) := funext eQ.
  by rewrite eQs eWB in hLQ.
have hcT' : cT <= 2 * 'C(n, j.+1)%:R * t.
  by move: hWT; rewrite eWT eT -EFinM lee_fin natrM.
have hcT : cT <= 2 * nr ^+ j.+1 * t.
  apply: le_trans hcT' _.
  apply: (ler_wpM2r (fine_ge0 hMT0)).
  apply: ler_wpM2l; first exact: ler0n.
  by rewrite -natrX ler_nat deformation_binomial_le.
have hcB : cB <= deformation_boundary_bound n j b.
  rewrite /cB /deformation_boundary_bound; case: ifP=> _; first exact: lexx.
  by move: hWB; rewrite eWB eB -EFinM lee_fin natrM.
apply: (@mass_from_weight_limits cR cQ t b cT cB eT eB
  (fine_ge0 hMT0) (fine_ge0 hMB0) (fine_ge0 hWT0) hcT hcB _ _ hRL hQL).
- move=> i; rewrite /cR -eR.
  exact: (@nu_deformation_primary_weight_bound R h2 n j.+1 a
    (Rs i) (hRepR i) (hFR i)).
move=> i; rewrite /cQ; case: ifP=> hj0.
  have eJ : J j a (hRepQ i) = M j (Qs i).
    have eExponent := congr1
      (admissible_weight_integral (fun x => u j (x + a)) (hRepQ i))
      (eqP hj0).
    by rewrite eExponent deformation_weight_integral_zero.
  by rewrite eJ -eMQ.
rewrite -eQ.
exact: (@nu_deformation_primary_weight_bound R h2 n j a
  (Qs i) (hRepQ i) (hFQ i)).
Qed.
End NuDeformationUnitMassPositive.
