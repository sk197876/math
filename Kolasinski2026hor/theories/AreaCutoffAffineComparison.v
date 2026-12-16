(** MK2, Lemma 7.6. Construct the vector affine comparison
    on the half ball and estimate the Hessian of its cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormRegularity NormRegularityOperations
  NormDifferentialUP NormDifferentialDirectional NormClassOneUP NormClassOneRestriction FiniteCoordinates EuclideanCoordinateTopology EuclideanLebesgueDimensions EuclideanBallVolume
  CurrentMapDifferential CurrentClassOneMapDifferential DifferenceQuotientBasics NormClassOneDirectionalField SmoothCompactSet
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm MeasurableFunctionUP.
From GT2001 Require Import SobolevTraceGradientApproximation PotentialMorreyMollification SobolevClassicalGradient.
From Giusti2003 Require Import DirichletGradientAssembly.
From Menne2013 Require Import InteriorCoordinateLpSum.
From MK2 Require Import AreaScalarClassicalCoordinates AreaScalarInnerAffineError
  AreaAffineErrorClassical AreaCutoffDerivatives AreaCutoffClassicalField
  AreaScalarCutoffAgreement AreaAffineCutoffNormBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutoffAffineComparison.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Local Notation U r := [set x : T | NX (x-(0:T)) < r].
Local Notation hU r := (@gt_ball_norm_domain_interior R m (0:T) r).
Local Notation mu s := (measure_restrict Leb (U s)).
Local Notation hm s := (measure_restrict_is_measure hLeb (U s)).
Local Notation mass s := (@euclidean_unit_ball_volume R m * s^+m).
Local Notation I s f b := (is_measure_integral (mu s) (real_total_integrand f) b%:E).
Local Notation L s p := (total_scalar_lp (mu s) p%:E).
Local Notation N s p := (finite_total_scalar_lp_norm (mu s) p%:E).
Local Notation Len f := (fun x : T => NX (@gt_classical_gradient R m f x)).
Local Notation D := (@current_map_differential R m k).
Local Notation J := [the finType of (('I_m * 'I_k) * 'I_m)%type].

Theorem mk2_7_6_cutoff_affine_hessian_bound (p : R) :
  (0 < m)%N -> m%:R < p ->
  exists C : R, 0 < C /\
  forall r (u : X -> Y) (Du : 'I_k -> X -> Hom X R^o)
    (Hu : 'I_m -> 'I_k -> X -> Hom X R^o) (A : R),
    0 < r -> 0 <= A -> norm_class_all_orders GX GY (U r) u ->
    (forall j, norm_class_all_orders GX GS (U r) (fun x => u x j) /\
      is_norm_class_one_field NX NS (U r) (fun x => u x j) (Du j)) ->
    (forall i j x, Du j x (e i)=D (U r) u x (e i) j) ->
    (forall i j, norm_class_all_orders GX GS (U r) (fun x => Du j x (e i)) /\
      is_norm_class_one_field NX NS (U r) (fun x => Du j x (e i)) (Hu i j)) ->
    (forall i j l, L (r/2) p (fun x => Hu i j x (e l))) ->
    (forall i j l, N (r/2) p (fun x => Hu i j x (e l)) <= A) ->
    (forall i j, N (r/2) p (Len (Hu i j)) <= A) ->
    exists (a : Y) (b : H) (V : X -> H) (V2 : 'I_m -> 'I_k -> X -> Hom X R^o),
      (forall i j, I (r/2) (fun x : T => D (U r) u x (e i) j) (b (e i) j * mass (r/2))) /\
      (forall j, I (r/2) (fun x : T => (u x-b x) j) (a j * mass (r/2))) /\
      (forall x, NX x <= r/4 -> V x=D (U r) u x-b) /\
      (forall x, NX x = r/2 -> V x=0) /\
      (forall i j, is_norm_class_one_field NX NS setT (fun x => V x (e i) j) (V2 i j)) /\
      (forall i j x, ~ U (r/2) x -> V2 i j x=0) /\
      (forall i j l, L (r/2) p (fun x => V2 i j x (e l))) /\
      let length x := \sum_(z : J) `|V2 z.1.1 z.1.2 x (e z.2)| in
      L (r/2) p length /\ N (r/2) p length <= C * A.
Proof.
move=> hm0 hmP.
have [A1 [A2 [hA1 [hA2 hCut]]]] := @mk2_7_6_cutoff_derivatives R m.
pose q := ((2:R)^+m)/2.
pose C0 := 1+2 * A1 * q+A2 * m%:R * q^+2.
have hq : 0 <= q by rewrite /q divr_ge0 ?exprn_ge0 ?ler0n.
have hC0 : 0 < C0 by rewrite /C0 !ltr_wpDr ?ltr01 ?mulr_ge0 ?exprn_ge0 ?ler0n ?ltW.
pose C := 1+#|J|%:R * C0.
exists C; split; first by rewrite /C ltr_wpDr ?ltr01 ?mulr_ge0 ?ler0n ?ltW.
move=> r u Du Hu A hr hA hu hDu hEq hHu hHL hHle hRow.
pose s := r/2.
have hs : 0 < s by rewrite /s divr_gt0 ?ltr0n.
have hsr : s < r by rewrite /s ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have hSU : U s `<=` U r by move=> x hx; exact: lt_trans hx hsr.
have hp : 1 <= p by apply: le_trans _ (ltW hmP); rewrite ler1n; exact hm0.
have hChoice j := @mk2_7_6_scalar_inner_affine_error R m r p (fun x => u x j) (Du j)
  (fun i => Hu i j) A hm0 hmP hr hA (hDu j).1 (hDu j).2 (fun i => hHu i j)
  (fun i l => hHL i j l) (fun i => hRow i j).
have [aj hAJ] := choice hChoice.
have [bj hab] := choice hAJ.
pose a := [ffun j : 'I_k => aj j].
pose b := @giusti_10_61_assemble_gradient R m k (fun i j => bj j (e i)).
have eB i j : b (e i) j=bj j (e i) by rewrite /b giusti_10_61_assembled_gradientE.
have eB' x j : b x j=bj j x.
  rewrite -{1 2}(euclidean_coordinate_expansion x) -!hom_as_linearE !linear_sum sum_ffunE.
  apply: eq_bigr=> i _.
  by rewrite !linearZ !hom_as_linearE ffunE eB.
pose u0 x := u x-(b x+a).
pose uj j x := u x j-(bj j x+aj j).
have eU j x : u0 x j=uj j x.
  by rewrite /u0 /uj /a !ffunE eB'.
have [hU0 hDU0] := @mk2_7_6_smooth_affine_error R m Y NY GY (U r) (hU r)
  u (D (U r) u) a b hu (current_map_differential_class_one_field (hu 1%N)).
have [phi [Dp [D2p [K [hP [hK [hKS [hPO [hP01 [hP1 [hPD [hP2 [hPDb [hP2b hPM]]]]]]]]]]]]]] :=
  hCut r hr.
have eU0 : U r=[set x : T | NX x < r] by apply/seteqP; split=> x /=; rewrite subr0.
have [hv [hvo [hDvo hvq]]] := @mk2_7_6_classical_cutoff_field R m k r u0 phi K hr
  ltac:(by rewrite -eU0) hP hK hKS hPO hP1.
pose v x := phi x*:u0 x.
pose V := D setT v.
have hvq' x : NX x <= r/4 -> V x=D (U r) u x-b.
  move=> hx; rewrite /V hvq // -eU0.
  have hxU : U r x.
    change (NX (x-(0:T))<r).
    have hrq : r/4 < r by clear -hr; lra.
    rewrite subr0; exact (le_lt_trans hx hrq).
  exact (norm_differential_unique GX GY (current_class_one_map_differential (hU0 1%N) hxU)
    (norm_class_one_differential hDU0 hxU)).
have [Dv [V2 [hDv [heV hV2]]]] := @mk2_7_6_scalar_coordinate_classical_fields R m k setT v hv.
have hV2C i j : is_norm_class_one_field NX NS setT (fun x => V x (e i) j) (V2 i j).
  have eF : (fun x => V x (e i) j) = (fun x => Dv j x (e i)).
    by apply: funext=> x; rewrite heV.
  by rewrite eF; exact (hV2 i j).2.
have hV2Off i j x : ~ U s x -> V2 i j x=0.
  move=> hx.
  pose KS := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I) hK.
  have hD0 z : ~ K z -> V z (e i) j=0.
    by move=> hz; rewrite /V (hDvo z hz) hom_zeroE ffunE.
  have h := @norm_differential_zero_off_compact R X R^o NX NS GX GS KS
    (fun z => V z (e i) j) (V2 i j) hD0
    (fun z => norm_class_one_differential (hV2C i j) (a := z) Logic.I).
  apply: h=> hxK; apply: hx.
  change (NX (x-(0:T))<s).
  by rewrite subr0; exact: hKS.
have hW j i l : L s p (fun x => V2 i j x (e l)) /\
    N s p (fun x => V2 i j x (e l)) <= C0 * A.
  pose Fj i x := Du j x (e i)-bj j (e i).
  pose Hj i l x := Hu i j x (e l).
  have hErr := (hab j).2.2.
  have eVj : (fun x => v x j)=(fun x => phi x * uj j x).
    by apply: funext=> x; rewrite /v ffunE eU.
  have hvj := (hDv j).2.
  rewrite eVj in hvj.
  have hFull : U s `<=` setT by [].
  have hPs t : norm_class GX GS (U s) phi t :=
    norm_class_open_restriction hFull (hU s) (hP t).
  have hPDs := norm_class_one_field_open_restriction hFull (hU s) hPD.
  have hP2s e0 : norm_class_all_orders GX GS (U s) (fun x => Dp x (e e0)) /\
      is_norm_class_one_field NX NS (U s) (fun x => Dp x (e e0)) (D2p e0).
    split.
    - move=> t; exact: (norm_class_open_restriction hFull (hU s) ((hP2 e0).1 t)).
    exact: (norm_class_one_field_open_restriction hFull (hU s) (hP2 e0).2).
  have hPhiAbs x : `|phi x| <= 1 by rewrite ger0_norm ?(andP (hP01 x)).1 //; exact: (andP (hP01 x)).2.
  have hA1r : 0 <= A1/r by rewrite divr_ge0 ?(ltW hA1) ?(ltW hr).
  have hA2r : 0 <= A2/(r^+2) by rewrite divr_ge0 ?exprn_ge0 ?(ltW hA2) ?(ltW hr).
  have [hL hBound] := @mk2_7_6_scalar_cutoff_hessian_agreement R m s p phi (uj j)
    Dp D2p Fj Hj (A1/r) (A2/(r^+2)) (Dv j) (fun e0 => V2 e0 j) hm0 hmP hs
    hPs hPDs hP2s hA1r hA2r hPhiAbs hPDb hP2b
    (hPM (U s)).1 (hPM (U s)).2.1 (hPM (U s)).2.2
    hErr.1 (fun e0 => conj (hErr.2.2.1 e0).1 (hErr.2.2.1 e0).2.1)
    (fun e0 l0 => conj (hHL e0 j l0) (hErr.2.2.2 e0 l0)) hvj
    (fun e0 => (hV2 e0 j).2) i l.
  split; first exact hL.
  have eQ : (2:R)^+m * s=q * r by rewrite /q /s; ring.
  have hUle := hErr.2.1.
  have hFle e0 := (hErr.2.2.1 e0).2.2.
  rewrite eQ in hUle hFle.
  exact (@mk2_7_6_affine_cutoff_entry_bound R m r A1 A2 q A
    (N s p (Hj i l)) (N s p (Fj i)) (N s p (Fj l)) (N s p (uj j))
    (N s p (fun x => V2 i j x (e l))) hr (ltW hA1) (ltW hA2) hq hA
    (hHle i j l) (hFle i) (hFle l) hUle hBound).
exists a,b,V,V2; split.
- move=> i j.
  have eD : (fun x : T => D (U r) u x (e i) j)=(fun x : T => Du j x (e i)).
    by apply: funext=> x; exact (esym (hEq i j x)).
  rewrite eD eB; exact ((hab j).1 i).
split.
- move=> j.
  have he : (fun x : T => (u x-b x) j)=(fun x : T => u x j-bj j x).
    by apply: funext=> x; rewrite !ffunE eB'.
  by rewrite he /a ffunE; exact (hab j).2.1.
split; first exact hvq'.
split.
- move=> x hx; apply: hDvo=> hxK.
  have h : NX x < s := hKS x hxK.
  by move: h; rewrite hx /s ltxx.
split; first exact hV2C.
split; first exact hV2Off.
split; first by move=> i j l; exact (hW j i l).1.
pose d x := \sum_(z : J) `|V2 z.1.1 z.1.2 x (e z.2)|.
have [hL hSum] := @menne_3_6_interior_coordinate_abs_sum R T J (mu s) (hm s) p
  (fun z x => V2 z.1.1 z.1.2 x (e z.2)) hp (fun z => (hW z.1.2 z.1.1 z.2).1).
split; first exact hL.
apply: le_trans hSum _.
have hLe : (\sum_(z : J) N s p (fun x => V2 z.1.1 z.1.2 x (e z.2))) <=
    \sum_(z : J) C0 * A.
  by apply: ler_sum=> z _; exact (hW z.1.2 z.1.1 z.2).2.
apply: le_trans hLe _.
have eC : (\sum_(z : J) C0 * A) = (#|J|%:R * C0) * A.
  rewrite sumr_const cardT -cardE -mulr_natl; ring.
rewrite eC.
have hBC : #|J|%:R * C0 <= C by rewrite /C addrC lerDl ler01.
exact (ler_wpM2r hA hBC).
Qed.
End CutoffAffineComparison.
