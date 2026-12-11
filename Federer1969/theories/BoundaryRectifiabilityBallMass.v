(** Federer (1969), 4.2.15, pp. 411–412: the function
    f(r) = ||T|| B(a,r) of the printed proof.  It is real valued and
    nondecreasing when M(T) < infinity, and the measure of the band
    {x : r < |x - a| < r + h} is at most f(r + h) - f(r); this is
    the comparison between the slice estimate of 4.2.1, p. 395, and
    the derivative f'(r) on p. 412, line 3.  The file also proves the
    scalar step turning the isoperimetric inequality of 4.2.10 with
    M(boundary) <= f(r)^((m-1)/m) / 4 into M(S) <= f(r) / 4
    (p. 412, lines 6–8). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct NormOpenDomainLaws CurrentDomain CurrentSpaces
  CurrentMassSealed CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentSlicesUP CurrentSliceMass MeasureUP MeasureBasic RealPower
  RealPowerNaturalHausdorff RealPowerExponentOrder
  BoundaryRectifiabilityBallSlice.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BallMassFunction.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation UT := (current_domain R n Full).
Variable k : nat.
Variable T : C k.
Hypothesis hT : @is_integration_representable_current R h2 n k Full hFull T.
Variable a : X.
Local Notation muT := (@NormalisedCurrent.measure R h2 n k Full hFull T hT).
Local Notation sub r :=
  (@current_slice_closed_sublevel R n Full (ball_distance a) r).
Local Notation hm := (measurable_restriction_variation_measure hT).

(** Source for [ball_mass]: f(r) = ||T|| B(a,r), Federer 4.2.15,
    p. 411, with B(a,r) = {x : |x - a| <= r}. *)
Definition ball_mass (r : R) : R := fine (muT (sub r)).

Hypothesis hFinite : (@CurrentMass.value R h2 n k Full hFull T < +oo)%E.

(** Source for [ball_mass_value]: ||T|| B(a,r) is finite when
    M(T) < infinity, Federer 4.1.7, p. 358. *)
Lemma ball_mass_value r : muT (sub r) = (ball_mass r)%:E.
Proof.
have h0 := measure_nonnegative hm (sub r).
rewrite /ball_mass fineK // ge0_fin_numE //.
exact: le_lt_trans (measurable_restriction_variation_le_mass hT _) hFinite.
Qed.

(** Source for [ball_mass_ge0]: f(r) >= 0, Federer 4.2.15,
    p. 411. *)
Lemma ball_mass_ge0 r : 0 <= ball_mass r.
Proof.
by rewrite -lee_fin -ball_mass_value; exact: measure_nonnegative hm _.
Qed.

(** Source for [ball_mass_nondecreasing]: f is nondecreasing,
    Federer 4.2.15, p. 411. *)
Lemma ball_mass_nondecreasing r s : r <= s -> ball_mass r <= ball_mass s.
Proof.
move=> hrs; rewrite -lee_fin -!ball_mass_value.
by apply: (measure_mono hm) => x /= hx; exact: le_trans hx hrs.
Qed.

(** Source for [ball_band_mass_le]: ||T|| {x : r < |x - a| < r + h}
    <= f(r + h) - f(r), Federer 4.2.15, p. 412, line 3, comparing
    4.2.1, p. 395, with the derivative of f. *)
Lemma ball_band_mass_le r h : 0 < h ->
  (muT (@current_slice_band R n Full (ball_distance a) r h) <=
    (ball_mass (r + h) - ball_mass r)%:E)%E.
Proof.
move=> hh.
have hA := @current_slice_closed_sublevel_measurable R h2 n Full hFull
  (ball_distance a) (ball_distance_continuous (a:=a)) k T hT r.
have hSplit := hA (sub (r + h)).
have hI : sub (r + h) `&` sub r = sub r.
  apply/seteqP; split=> [x [_ hx] //|x hx]; split=> //=.
  by apply: (le_trans hx); rewrite lerDl ltW.
rewrite hI !ball_mass_value in hSplit.
rewrite EFinB hSplit addeAC subee // add0e.
apply: (measure_mono hm) => x /= /andP [hrx hxr]; split.
- exact: ltW.
- by rewrite /current_slice_closed_sublevel /= leNgt hrx.
Qed.
End BallMassFunction.

Section IsoperimetricScalar.
Variable R : realType.

(** Source for [isoperimetric_power_bound]: for s, y >= 0 and
    m = j + 2, s^((m-1)/m) <= y^(m-1) / 4 implies s <= y^m / 4;
    the scalar step of Federer 4.2.15, p. 412, lines 6–8, where
    y = f(r)^(1/m). *)
Lemma isoperimetric_power_bound (j : nat) (s y : R) :
  0 <= s -> 0 <= y ->
  real_power s (j.+1%:R / j.+2%:R) <= y ^+ j.+1 / 4 ->
  s <= y ^+ j.+2 / 4.
Proof.
move=> hs hy hle.
have hp : 0 < j.+1%:R / j.+2%:R :> R by rewrite divr_gt0 ?ltr0n.
have hy4 : 0 <= y ^+ j.+1 / 4 by rewrite divr_ge0 ?exprn_ge0.
rewrite real_power_le_root // in hle.
apply: (le_trans hle).
rewrite real_power_product ?exprn_ge0 ?invr_ge0 //.
rewrite -(real_power_natural_exponent j.+1 hy).
rewrite real_power_positive_iterate ?ltr0n ?invr_gt0 //.
have -> : j.+1%:R * (j.+1%:R / j.+2%:R)^-1 = j.+2%:R :> R.
  by rewrite invf_div mulrCA divff ?mulr1 // pnatr_eq0.
rewrite real_power_natural_exponent //.
apply: ler_wpM2l; first exact: exprn_ge0.
have hq : 1 <= (j.+1%:R / j.+2%:R)^-1 :> R.
  by rewrite invf_div ler_pdivlMr ?ltr0n // mul1r ler_nat.
apply: (le_trans (real_power_exponent_order_below_one _ _ ltr01 hq)).
- by rewrite invr_ge0.
- by rewrite invf_le1 ?ler1n // ltr0n.
by rewrite real_power_one_exponent // invr_ge0.
Qed.
End IsoperimetricScalar.
