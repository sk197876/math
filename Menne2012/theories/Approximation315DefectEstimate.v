(** Menne (2010), proof of Lemma 3.15(3), pp. 393–394.
    Combine the short-fibre covering bound with the projection bound
    and the coarea estimate to obtain the constant in (3). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal lra ring.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit.
From Menne2010 Require Import ApproximationStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectEstimate.
Variables (R : realType) (X Y : choiceType).
Variables (mu : set X -> \bar R) (Leb : set Y -> \bar R) (p : X -> Y).
Variables (C B : set X) (base full short exceptional : set Y).
Variables (n Q : nat) (c delta v : R).
Local Notation C3 := (base `\` (full `\` (p @` B))).
Local Notation D3 := (C `&` (p @^-1` C3)).
Local Notation power := ((5 : R) ^+ n).
Local Notation q := (Q%:R : R).
Local Notation short_const := (6 * power).
Local Notation gamma_small := (3 + 2*q + (12*q+6)*power).
Local Notation gamma_large := (4*(q+2)/delta).

Hypotheses (measure_mu : is_measure mu) (measure_L : is_measure Leb).
Hypothesis sub_full : full `<=` base.
Hypothesis sub_short : short `<=` base.
Hypothesis full_measurable : measure_measurable Leb full.
Hypothesis disjoint_fs : full `&` short = set0.
Hypothesis cover_base : base `<=` full `|` short `|` exceptional.
Hypothesis null_exceptional : Leb exceptional = 0%E.
Hypothesis volume_base : Leb base = v%:E.
Hypothesis coarea : forall W : set Y,
    (c%:E * mu (C `&` (p @^-1` W)) <=
      mu (B `&` (p @^-1` W)) + q%:E * Leb (full `&` W) +
        (Q.-1%:R : R)%:E * Leb (short `&` W))%E.

(** The small-bad-set case in the proof of (3) has positive measure
    of full fibres. The base volume is the sum of the two fibre strata. *)
Lemma menne_3_15_full_base_positive :
  (0 < Q)%N -> 0 < delta -> 0 < v ->
  (forall x, C x -> base (p x)) ->
  (((q - 1 + delta / 2) * v)%:E <= c%:E * mu C)%E ->
  (mu B <= ((delta/4)*v)%:E)%E ->
  (0 < Leb full)%E /\ (Leb short <= (4/delta)%:E * Leb full)%E.
Proof.
move=> Q0 delta0 v0 project lower small.
have strict_fin S : S `<=` base -> Leb S \is a fin_num.
  move=> S_base; rewrite (ge0_fin_numE (measure_nonnegative measure_L S)).
  apply: le_lt_trans (@measure_mono R Y Leb measure_L S base S_base) _.
  by rewrite volume_base ltey.
have fin_full := strict_fin full sub_full.
have fin_short := strict_fin short sub_short.
have full0 : 0 <= fine (Leb full).
  by have h := @measure_nonnegative R Y Leb measure_L full; move: h; rewrite -(fineK fin_full) lee_fin.
have short0 : 0 <= fine (Leb short).
  by have h := @measure_nonnegative R Y Leb measure_L short; move: h; rewrite -(fineK fin_short) lee_fin.
have base_cut : base `\` full `<=` short `|` exceptional.
  move=> y [by0 not_f]; have [[fy|sy]|ey] := @cover_base y by0.
  - by exfalso; exact: not_f fy.
  - by left.
  - by right.
have measure_cut : Leb (base `\` full) = Leb short.
  apply/eqP; rewrite eq_le; apply/andP; split.
    by have h := @measure_binary_cover R Y Leb measure_L _ _ _ base_cut;
      rewrite null_exceptional adde0 in h.
  apply: (@measure_mono R Y Leb measure_L)=> y sy; split; first exact: sub_short y sy.
  move=> fy; have empty : (full `&` short) y by split.
  by move: empty; rewrite disjoint_fs.
have partition : v = fine (Leb full) + fine (Leb short).
  have h := full_measurable base.
  rewrite volume_base (setIidr sub_full) measure_cut
    -(fineK fin_full) -(fineK fin_short) -EFinD in h.
  exact: EFin_inj h.
have C_base : C `&` (p @^-1` base) = C.
  apply/seteqP; split=> [x [] // | x Cx]; split=> //.
  exact: project x Cx.
have upper := coarea base.
rewrite C_base (setIidl sub_full) (setIidl sub_short) in upper.
have qpred : (Q.-1%:R : R) = q - 1.
  case: Q Q0=> // k _.
  by change ((k%:R : R) = k.+1%:R - 1); rewrite -natr1 addrK.
have bad_bound := @measure_mono R X mu measure_mu (B `&` (p @^-1` base)) B (fun _ hx => hx.1).
have bound := le_trans lower (le_trans upper (leeD2r _ (leeD2r _ (le_trans bad_bound small)))).
move: bound; rewrite qpred -(fineK fin_full) -(fineK fin_short) -!EFinM -!EFinD lee_fin => bound.
have lhs : (q - 1 + delta/2)*v = (q-1)*v + (delta/2)*v by rewrite mulrDl.
have rhs : delta/4*v + q*fine (Leb full) + (q-1)*fine (Leb short) =
    (q-1)*v + (delta/4)*v + fine (Leb full).
  rewrite {2}partition; ring.
have full_lower : delta/4*v <= fine (Leb full).
  by move: bound; rewrite lhs rhs; lra.
split.
  rewrite -(fineK fin_full) lte_fin; apply: lt_le_trans full_lower.
  by rewrite mulr_gt0 // divr_gt0 ?ltr0n.
rewrite -(fineK fin_full) -(fineK fin_short).
change (is_true (fine (Leb short) <= (4/delta)*fine (Leb full))).
have positive_part : 0 <= delta/4 * fine (Leb full).
  by rewrite mulr_ge0 // divr_ge0 ?ltW ?ler0n.
have bound_short : delta/4 * fine (Leb short) <= fine (Leb full).
  rewrite partition mulrDr in full_lower.
  by apply: le_trans _ full_lower; rewrite lerDr.
have rightE : (4/delta)*fine (Leb full) = (4*fine (Leb full))/delta by ring.
rewrite rightE ler_pdivlMr //.
have multiply := ler_wpM2r (ler0n R 4) bound_short.
have h : delta/4 * fine (Leb short) * 4 = fine (Leb short)*delta by field.
by move: multiply; rewrite h [in leRHS]mulrC.
Qed.

(** Final estimate in (3). In the small-bad-set case the preceding
    Vitali argument supplies the bound on the short fibres. *)
Theorem menne_3_15_defect_estimate :
  (0 < Q)%N -> 0 < delta -> 0 <= v -> 1/2 <= c ->
  (mu C <= ((q+1)*v)%:E)%E ->
  (Leb (p @` B) <= mu B)%E ->
  ((mu B <= ((delta/4)*v)%:E)%E -> (Leb short <= short_const%:E * mu B)%E) ->
  (Leb C3 + mu D3 <= (menne_3_15_gamma3 n Q delta)%:E * mu B)%E.
Proof.
move=> Q0 delta0 v0 c_half mass_C projection short_bound.
have c0 : 0 <= c by lra.
have mass0 := measure_nonnegative measure_mu B.
have q0 : 0 <= q by rewrite ler0n.
have q0E : (0 <= q%:E)%E by rewrite lee_fin.
have short0 : 0 <= short_const by rewrite mulr_ge0 ?ler0n ?exprn_ge0.
have C3_base : C3 `<=` base by move=> y [].
have D3_C : D3 `<=` C by move=> x [].
have max_bound u : u <= menne_3_15_gamma3 n Q delta ->
    (u%:E * mu B <= (menne_3_15_gamma3 n Q delta)%:E * mu B)%E.
  move=> h.
  have compare : (u%:E <= (menne_3_15_gamma3 n Q delta)%:E)%E by rewrite lee_fin.
  exact: (@lee_wpmul2r R (mu B) mass0 _ _ compare).
case: (leP (mu B) ((delta/4)*v)%:E)=> small; last first.
  apply: le_trans _ (max_bound gamma_large (ltac:(by rewrite /menne_3_15_gamma3 le_max lexx orbT))).
  have C3_v := @measure_mono R Y Leb measure_L C3 base C3_base.
  rewrite volume_base in C3_v.
  have D3_v := le_trans (@measure_mono R X mu measure_mu D3 C D3_C) mass_C.
  apply: le_trans (leeD C3_v D3_v) _.
  have large0 : 0 <= gamma_large.
    apply: divr_ge0 (ltW delta0); apply: mulr_ge0; first by rewrite ler0n.
    by apply: addr_ge0; rewrite ler0n.
  have large0E : (0 <= gamma_large%:E)%E by rewrite lee_fin.
  have smallE : (((delta/4)*v)%:E <= mu B)%E := ltW small.
  apply: le_trans _ (@lee_wpmul2l R (gamma_large%:E) large0E _ _ smallE).
  rewrite -EFinD -EFinM lee_fin.
  have -> : gamma_large * (delta/4*v) = (q+2)*v.
    by field; rewrite ?gt_eqF.
  have -> : v + (q+1)*v = (q+2)*v by ring.
  exact: lexx _.
have C3_cover : C3 `<=` (short `|` (p @` B)) `|` exceptional.
  move=> y [base_y no_clean]; have [[fy|zy]|ny] := @cover_base y base_y.
  - left; right; apply: contrapT=> not_image; apply: no_clean; by split.
  - by left; left.
  - by right.
have C3_bound : (Leb C3 <= (1+short_const)%:E * mu B)%E.
  apply: le_trans (@measure_binary_cover R Y Leb measure_L _ _ _ C3_cover) _.
  rewrite null_exceptional adde0.
  apply: le_trans (@measure_binary_cover R Y Leb measure_L _ _ _ (fun _ hy => hy)) _.
  have bounds := leeD (short_bound small) projection.
  rewrite EFinD ge0_muleDl ?lee_fin ?short0 ?ler01 // mul1e [in leRHS]addeC.
  exact: bounds.
have qpred : (Q.-1%:R : R) <= q by rewrite ler_nat; exact: leq_pred.
have split_bound : (Leb (full `&` C3) + Leb (short `&` C3) <= Leb C3)%E.
  rewrite [in leRHS](full_measurable C3) (setIC full C3).
  apply: leeD2l.
  apply: (@measure_mono R Y Leb measure_L)=> y [sy Cy]; split=> //.
  move=> fy; have empty : (full `&` short) y by split.
  by move: empty; rewrite disjoint_fs.
have coarea_C3 := coarea C3.
have upper : (c%:E * mu D3 <= mu B + q%:E * Leb C3)%E.
  apply: le_trans coarea_C3 _.
  rewrite -addeA.
  apply: leeD.
  - by apply: (@measure_mono R X mu measure_mu)=> x [].
  - apply: le_trans _ (@lee_wpmul2l R q%:E q0E _ _ split_bound).
    rewrite ge0_muleDr ?measure_nonnegative //; apply: leeD2l.
    have qcomp : (((Q.-1%:R : R)%:E) <= q%:E)%E by rewrite lee_fin.
    exact (@lee_wpmul2r R (Leb (short `&` C3))
      (measure_nonnegative measure_L _) _ _ qcomp).
have D3_bound : (mu D3 <= (2*(1+q*(1+short_const)))%:E * mu B)%E.
  have half_bound := lee_wpmul2r (measure_nonnegative measure_mu D3)
    (ltac:(by rewrite lee_fin; exact: c_half) : ((1/2 : R)%:E <= c%:E)%E).
  have estimate := le_trans half_bound (le_trans upper (leeD2l (mu B)
    (@lee_wpmul2l R q%:E q0E _ _ C3_bound))).
  have coefficient0 : 0 <= q*(1+short_const) by apply: mulr_ge0=> //; lra.
  have sumE : ((1+q*(1+short_const))%:E * mu B =
      mu B + q%:E*((1+short_const)%:E*mu B))%E.
    by rewrite EFinD ge0_muleDl ?lee_fin ?coefficient0 ?ler01 // mul1e muleA -EFinM.
  rewrite -sumE in estimate.
  have scaled := lee_wpmul2l (ltac:(by rewrite lee_fin ler0n) : (0 <= (2 : R)%:E)%E) estimate.
  move: scaled; rewrite !muleA -!EFinM.
  have -> : (2*(1/2) : R) = 1 by field.
  by rewrite mul1e.
apply: le_trans _ (max_bound gamma_small (ltac:(by rewrite /menne_3_15_gamma3 le_max lexx))).
have estimate := leeD C3_bound D3_bound.
have coeffD0 : 0 <= 2*(1+q*(1+short_const)).
  by apply: mulr_ge0; [rewrite ler0n | apply: addr_ge0=> //; apply: mulr_ge0=> //; lra].
have coeffC0 : 0 <= 1+short_const by lra.
have gammaE : 1+short_const + 2*(1+q*(1+short_const)) = gamma_small by ring.
by rewrite -gammaE EFinD ge0_muleDl ?lee_fin ?coeffD0 ?coeffC0 //.
Qed.

End DefectEstimate.
