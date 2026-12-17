(** Federer (1969), 4.3.4, p. 441: finite flat length of the
    averaged slicing curve and continuity at the levels where
    neither original variation measure has an atom. The interval
    estimates come from 4.2.1, p. 396, with its corrected bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentBoundary CurrentMassSealed CurrentMassRepresentation
  CompactRepresentedCurrentMass
  CurrentIntegrationCriterion NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP NormalCurrentsUP NormalCurrentBoundary NormalCurrentFiniteMass
  SmoothCompactSet FlatCurrentSpaces CurrentSlicesUP CurrentSliceRelations CurrentSliceFlatLength
  CurveVariationUP CurveJumpVariationLower ExtendedSupremumUP ExtendedRealBounds ExtendedRealOrderLimit
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureFiniteAdditivity MeasureContinuityAbove
  ExtendedRealReciprocalBounds RealLatticeTruncationLimits SliceScalarReflection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Local Lemma slice_scalar_near_closed_band (R : realType) (r s d l t y : R) :
  `|r-s| < d -> (l=r /\ t=s \/ l=s /\ t=r) ->
  (l<y<=t)%R \/ (-t < -y <= -l)%R -> (r-d <= y <= r+d)%R.
Proof.
move=> hd hEnds hBand.
have hHi := le_lt_trans (ler_norm _) hd.
have hLo0 := ler_norm (-(r-s)); rewrite normrN in hLo0.
have hLo := le_lt_trans hLo0 hd.
case: hEnds hBand=> [[-> ->]|[-> ->]] [/andP [hl hu]|/andP [hl hu]];
  apply/andP; split; lra.
Qed.

Section SliceScalarLength.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation UT := (current_domain R n U).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation bd := (@current_boundary R h2 n m U hU).
Variable u : X -> R.
Hypothesis hu : continuous (u : XT -> real_line_metric R).
Local Notation v := (fun x : X => -u x).
Local Notation hv := (@slice_scalar_reflected_continuous R n u hu).
Variable T : C m.+1.
Hypothesis hN : @is_normal_current R h2 n U hU m.+1 T.
Variable K : smooth_compact_set hNX U.
Hypothesis hTK : @current_support R h2 n U hU m.+1 T `<=` smooth_compact_carrier K.
Local Notation hFN := (@flat_current_norm_is_norm R h2 n m U hU K).
Local Notation FM := (real_norm_metric_space hFN).
Local Notation L r := (@current_slice_flat_lift R h2 n m U hU K u hu T hN hTK r).
Local Notation Lneg r := (@current_slice_flat_lift R h2 n m U hU K v hv T hN hTK r).
Local Notation M := (@slice_scalar_mean_lift R h2 n m U hU u hu T hN K hTK).
Local Notation muT := (@NormalisedCurrent.measure R h2 n m.+1 U hU T hN.1.1).
Local Notation muB := (@NormalisedCurrent.measure R h2 n m U hU (bd T) hN.1.2).
Local Notation rep d P hP :=
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n d U hU P hP)).
Local Notation hmT := (distribution_representation_measure (rep m.+1 T hN.1.1)).
Local Notation hmB := (distribution_representation_measure (rep m (bd T) hN.1.2)).
Local Notation E w a b := (@current_slice_open_closed_band R n U w a b).
Local Notation Lvl r := (@current_slice_level R n U u r).

(** Source for [slice_scalar_variation_total_finite]: normality gives
    finite total mass for both measures in 4.3.4, p. 441. *)
Local Lemma slice_scalar_variation_total_finite : (muT setT < +oo)%E /\ (muB setT < +oo)%E.
Proof.
have hB := @normal_current_boundary R h2 n U hU m T hN.
split.
  rewrite -(@current_represented_mass_total R h2 n m.+1 U hU T hN.1.1).
  exact: (@compact_represented_current_finite_mass R h2 n m.+1 U hU T hN.1.1 hN.2).
rewrite -(@current_represented_mass_total R h2 n m U hU (bd T) hN.1.2).
exact: (@compact_represented_current_finite_mass R h2 n m U hU (bd T) hN.1.2 hB.2).
Qed.

(** Source for [slice_scalar_variation_value]: the two original
    variations of a normal current are finite on every subset. *)
Local Lemma slice_scalar_variation_value A :
  (fine (muT A))%:E = muT A /\ (fine (muB A))%:E = muB A.
Proof.
have [hT hB] := slice_scalar_variation_total_finite.
split; apply: fineK.
- rewrite (ge0_fin_numE (measure_nonnegative hmT A)).
  exact: le_lt_trans (measure_mono hmT (fun _ _ => Logic.I)) hT.
- rewrite (ge0_fin_numE (measure_nonnegative hmB A)).
  exact: le_lt_trans (measure_mono hmB (fun _ _ => Logic.I)) hB.
Qed.

Local Notation scalar_variation A := (fine (muT A) + fine (muB A)).
Local Notation cost a b := ((scalar_variation (E u a b) + scalar_variation (E v (-b) (-a)))/2).

(** Source for [slice_scalar_normal_mass_value]: the normal mass
    in 4.1.7, p. 358, is the sum of the two finite variations in
    4.3.4, p. 441. *)
Local Lemma slice_scalar_normal_mass_value :
  @current_normal_mass R h2 n U hU m.+1 T = (scalar_variation setT)%:E.
Proof.
by rewrite /current_normal_mass
  (@current_represented_mass_total R h2 n m.+1 U hU T hN.1.1)
  (@current_represented_mass_total R h2 n m U hU (bd T) hN.1.2)
  EFinD (slice_scalar_variation_value setT).1 (slice_scalar_variation_value setT).2.
Qed.

(** Source for [slice_scalar_interval_mass_add]: the adjacent bands
    in the corrected increment estimate of 4.2.1, p. 396, add
    their two variation measures. Supporting lemma. *)
Local Lemma slice_scalar_interval_mass_add w
    (hw : continuous (w : XT -> real_line_metric R)) a b c :
  a <= b -> b <= c ->
  scalar_variation (E w a b) + scalar_variation (E w b c) = scalar_variation (E w a c).
Proof.
move=> hab hbc.
have hCat := @current_slice_band_ordered_union R n U w a b c hab hbc.
have hDis x : E w a b x -> E w b c x -> False.
  move=> [_ hxb] [hbx _]; by move: (le_lt_trans hxb hbx); rewrite ltxx.
have hMeas d (P : C d) hP :=
  @current_slice_open_closed_band_measurable R h2 n U hU w hw d P hP a b.
have hT := @measure_disjoint_union R UT muT (E w a b) (E w b c)
  (hMeas m.+1 T hN.1.1) hDis.
have hB := @measure_disjoint_union R UT muB (E w a b) (E w b c)
  (hMeas m (bd T) hN.1.2) hDis.
rewrite hCat in hT hB.
apply: EFin_inj.
have hValT A := (slice_scalar_variation_value A).1.
have hValB A := (slice_scalar_variation_value A).2.
rewrite !EFinD !hValT !hValB hT hB.
exact: addeACA.
Qed.

(** Source for [slice_scalar_average_distance]: the corrected
    one-sided distance estimates of 4.2.1, p. 396, bound the
    increments of the mean curve in 4.3.4, p. 441. *)
Lemma slice_scalar_average_distance a b : a < b -> mdist (M a) (M b) <= cost a b.
Proof.
move=> hab.
have hp := @current_slice_plus_flat_length_distance R h2 n m U hU K u hu T hN hTK a b hab.
have hba : -b < -a by lra.
have hn := @current_slice_plus_flat_length_distance R h2 n m U hU K v hv T hN hTK
  (-b) (-a) hba.
rewrite -(slice_scalar_variation_value (E u a b)).2
  -(slice_scalar_variation_value (E u a b)).1 -EFinD lee_fin addrC in hp.
rewrite -(slice_scalar_variation_value (E v (-b) (-a))).2
  -(slice_scalar_variation_value (E v (-b) (-a))).1 -EFinD lee_fin addrC in hn.
rewrite /slice_scalar_mean_lift real_norm_metric_distanceE -scalerBr (real_seminorm_scale hFN.1)
  ger0_norm; last by rewrite invr_ge0 ler0n.
have hAlg (a1 a2 a3 a4 : FM) : (a1-a2)-(a3-a4) = (a1-a3)-(a2-a4).
  by rewrite !opprD !opprK [a1-a2+(-a3+a4)]addrACA.
rewrite hAlg.
have hTri := real_seminorm_triangle hFN.1 (L a-L b) (-(Lneg (-a)-Lneg (-b))).
rewrite (real_seminorm_negate hFN.1) (real_seminorm_subtract hFN.1 (Lneg (-a))) in hTri.
rewrite !real_norm_metric_distanceE in hp hn.
rewrite mulrC; apply: ler_wpM2r; first by rewrite invr_ge0 ler0n.
have hSum := le_trans hTri (lerD hp hn).
exact: hSum.
Qed.

(** Source for [slice_scalar_average_length_bound]: the averaged
    curve in 4.3.4, p. 441, has finite length by the corrected N(T)
    bound from 4.2.1, p. 396. *)
Theorem slice_scalar_average_length_bound a b :
  (curve_variation M a b <= @current_normal_mass R h2 n U hU m.+1 T)%E.
Proof.
have hMass0 A : 0 <= scalar_variation A.
  apply: addr_ge0.
  - have hPos := measure_nonnegative hmT A.
    by rewrite -(slice_scalar_variation_value A).1 lee_fin in hPos.
  - have hPos := measure_nonnegative hmB A.
    by rewrite -(slice_scalar_variation_value A).2 lee_fin in hPos.
have hCost0 a0 b0 : (0 <= (cost a0 b0)%:E)%E.
  rewrite lee_fin; apply: divr_ge0; last exact: ler0n.
  exact: addr_ge0 (hMass0 _) (hMass0 _).
have hUpper A : scalar_variation A <= scalar_variation setT.
  have hValT A0 := (slice_scalar_variation_value A0).1.
  have hValB A0 := (slice_scalar_variation_value A0).2.
  apply: lerD.
  - have h := @measure_mono R UT muT hmT A setT (fun _ _ => Logic.I).
    by rewrite -(hValT A) -(hValT setT) lee_fin in h.
  - have h := @measure_mono R UT muB hmB A setT (fun _ _ => Logic.I).
    by rewrite -(hValB A) -(hValB setT) lee_fin in h.
have hInc a0 b0 : a0 <= b0 -> ((mdist (M a0) (M b0))%:E <= (cost a0 b0)%:E)%E.
  move=> hab; move: hab; rewrite le_eqVlt=> /orP [/eqP ->|hlt].
    by rewrite mdistxx; exact: hCost0.
  rewrite lee_fin; exact: slice_scalar_average_distance hlt.
have hConcat a0 b0 c0 : a0 <= b0 -> b0 <= c0 ->
    ((cost a0 b0)%:E + (cost b0 c0)%:E <= (cost a0 c0)%:E)%E.
  move=> hab hbc; rewrite -EFinD lee_fin.
  have hAddU := @slice_scalar_interval_mass_add u hu a0 b0 c0 hab hbc.
  have hcb : -c0 <= -b0 by lra.
  have hba : -b0 <= -a0 by lra.
  have hAddV := @slice_scalar_interval_mass_add v hv (-c0) (-b0) (-a0) hcb hba.
  rewrite -mulrDl addrACA hAddU [scalar_variation (E v (-b0) (-a0)) + _]addrC hAddV.
  exact: lexx.
have hCostMass a0 b0 : ((cost a0 b0)%:E <= @current_normal_mass R h2 n U hU m.+1 T)%E.
  rewrite slice_scalar_normal_mass_value lee_fin ler_pdivrMr ?ltr0n //.
  have hn := lerD (hUpper (E u a0 b0)) (hUpper (E v (-b0) (-a0))).
  lra.
apply: extended_real_sup_least=> z [s [hs ->]].
have hChain := @metric_chain_sum_interval_cost_bound R FM M (fun a0 b0 => (cost a0 b0)%:E)
  s hCost0 hInc hConcat hs.1.
exact: le_trans hChain (hCostMass (head 0 s) (last 0 s)).
Qed.

(** Source for [slice_scalar_average_finite_length]: the finite
    flat length of the slicing curve in 4.3.4, p. 441. One finite
    bound applies to all ordered finite partitions of the real line. *)
Theorem slice_scalar_average_finite_length :
  exists c : R, forall a b, (curve_variation M a b <= c%:E)%E.
Proof.
exists (scalar_variation setT)=> a b.
rewrite -slice_scalar_normal_mass_value; exact: slice_scalar_average_length_bound.
Qed.

(** Source for [slice_scalar_near_level_small]: continuity from above
    by 2.1.3(5), p. 55, for intervals shrinking to a level in the
    proof of 4.3.4, p. 441. *)
Local Lemma slice_scalar_near_level_small r d (P : C d)
    (hP : @is_integration_representable_current R h2 n d U hU P) e :
  let mu := @NormalisedCurrent.measure R h2 n d U hU P hP in
  (mu setT < +oo)%E -> mu (Lvl r) = 0%E -> 0 < e ->
  exists delta : R, 0 < delta /\
    (mu [set x : UT | (r-delta <= u (set_val x) <= r+delta)%R] < e%:E)%E.
Proof.
move=> mu hFinite hNull he.
have hm := distribution_representation_measure (rep d P hP).
pose radius i : R := (i.+1%:R)^-1.
pose B i := [set x : UT | (r-radius i <= u (set_val x) <= r+radius i)%R].
have hp i : 0 < radius i by rewrite /radius invr_gt0 ltr0n.
have hMeas i : measure_measurable mu (B i).
  have -> : B i = @current_slice_closed_superlevel R n U u (r-radius i)
    `&` @current_slice_closed_sublevel R n U u (r+radius i).
    apply/seteqP; split=> x.
    - by move=> /andP hx.
    - by move=> hx; apply/andP.
  exact: (measure_measurable_intersection hm
    (@current_slice_closed_superlevel_measurable R h2 n U hU u hu d P hP (r-radius i))
    (@current_slice_closed_sublevel_measurable R h2 n U hU u hu d P hP (r+radius i))).
have hDecr i j : (i<=j)%N -> B j `<=` B i.
  move=> hij x /andP [hl hu1].
  have hRad : radius j <= radius i := @positive_reciprocal_nat_antitone R i j hij.
  apply/andP; split; lra.
have hInter : (\bigcap_i B i) = Lvl r.
  apply/seteqP; split=> x hx.
  - change (u (set_val x) = r).
    case: (eqVneq (u (set_val x)) r)=> // hNe.
    exfalso.
    have hpos : 0 < `|u (set_val x)-r| by rewrite normr_gt0 subr_eq0.
    have [i hi] := @positive_reciprocal_nat_small R _ hpos.
    have /andP [hl hu1] := hx i Logic.I.
    have hbad : `|u (set_val x)-r| <= radius i.
      rewrite ler_norml; apply/andP; split; lra.
    by move: (lt_le_trans hi hbad); rewrite ltxx.
  - move=> i _; apply/andP.
    change (u (set_val x)=r) in hx; rewrite hx.
    have hn := ltW (hp i); split; lra.
have hFirst := le_lt_trans
  (@measure_mono R UT mu hm (B 0%N) setT (fun _ _ => Logic.I)) hFinite.
have hLim := @measure_continuity_above R UT mu hm B hMeas hDecr hFirst.
rewrite hInter hNull in hLim.
have heE : (0<e%:E)%E by rewrite lte_fin.
have [i hi] := hLim.2.2 _ heE.
exists (radius i); split; first exact: hp.
exact: hi i (leqnn i).
Qed.

(** Source for [slice_scalar_average_continuous_at]: the continuity
    conclusion in Federer 4.3.4, p. 441, at levels with zero
    mass for the sum of the two variation measures. *)
Theorem slice_scalar_average_continuous_at r :
  muT (Lvl r) = 0%E -> muB (Lvl r) = 0%E ->
  {for (r : real_line_metric R), continuous (M : real_line_metric R -> FM)}.
Proof.
move=> hT0 hB0 W hW.
have [eps he hBW] := (metricType_numDomainType.nbhs_mdistP (M r) W).1 hW.
have [hFinT hFinB] := slice_scalar_variation_total_finite.
have he2 : 0 < eps/2.
  by apply: divr_gt0; [exact: he | rewrite ltr0n].
have [dT [hdT hDT]] := @slice_scalar_near_level_small r m.+1 T hN.1.1 (eps/2)
  hFinT hT0 he2.
have [dB [hdB hDB]] := @slice_scalar_near_level_small r m (bd T) hN.1.2 (eps/2)
  hFinB hB0 he2.
pose delta := Num.min dT dB.
have hDelta : 0 < delta by rewrite /delta lt_min hdT hdB.
apply: (metricType_numDomainType.nbhs_mdistP (r : real_line_metric R) _).2.
exists delta; first exact: hDelta.
move=> s hs; apply: hBW.
change (mdist (M r) (M s) < eps).
have hsDist : mdist (r : real_line_metric R) s < delta := hs.
rewrite real_line_metric_distanceE /delta lt_min in hsDist.
have /andP [hsT hsB] := hsDist.
have hRange l t : (l=r /\ t=s \/ l=s /\ t=r) ->
    forall A : set UT, (A = E u l t \/ A = E v (-t) (-l)) -> scalar_variation A < eps.
  move=> hEnds A hA.
  have hSub d : `|r-s| < d ->
      A `<=` [set x : UT | (r-d <= u (set_val x) <= r+d)%R].
    move=> hd x hx.
    apply: (@slice_scalar_near_closed_band R r s d l t (u (set_val x)) hd hEnds).
    case: hA hx=> -> hx.
    - by left; apply/andP.
    - by right; apply/andP.
  have hTa := le_lt_trans (measure_mono hmT (@hSub _ hsT)) hDT.
  have hBa := le_lt_trans (measure_mono hmB (@hSub _ hsB)) hDB.
  rewrite -(slice_scalar_variation_value A).1 lte_fin in hTa.
  rewrite -(slice_scalar_variation_value A).2 lte_fin in hBa.
  have hHalf : eps/2 + eps/2 = eps by field.
  by rewrite -hHalf; exact: ltrD hTa hBa.
have hCost l t : l<t -> (l=r /\ t=s \/ l=s /\ t=r) -> mdist (M l) (M t) < eps.
  move=> hlt hEnds; apply: le_lt_trans (slice_scalar_average_distance hlt) _.
  have hC1 := hRange l t hEnds (E u l t) (or_introl erefl).
  have hC2 := hRange l t hEnds (E v (-t) (-l)) (or_intror erefl).
  rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n.
  exact: ltrD hC1 hC2.
case: (ltgtP r s)=> hrs.
- exact: hCost r s hrs (or_introl (conj erefl erefl)).
- by rewrite metric_sym; exact: hCost s r hrs (or_intror (conj erefl erefl)).
- by rewrite hrs mdistxx.
Qed.
End SliceScalarLength.
