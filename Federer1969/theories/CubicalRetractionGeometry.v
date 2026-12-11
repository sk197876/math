(** Federer (1969), 4.2.6, p. 402: the geometric description of sigma_m
    on W'_(m+1) ~ W''_(n-m-1): "If c in Z^n_(m+1), then
    W'(c) /\ W''_(n-m-1) = {c}; for any x in W'(c) ~ {c},
    sigma_m(x) in [Clos W'(c)] ~ W'(c) and x lies on the line segment
    from c to sigma_m(x)."  The closure of W'(c) is written here as the
    closed cube [cubical_closed_cell c]; CubicalSkeletonTopology.v proves
    that it is the closure of W'(c).  The proof computes u_m and sigma_m
    on W'(c) from the defining condition of 4.2.6, p. 403, with the even
    lattice point z, z_i = c_i for even c_i and z_i = c_i - 1 for odd
    c_i: u_m(x) is the largest |x_i - c_i| with c_i even, and
    sigma_m(x) = c + (x - c)/u_m(x). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals zify lra ring.
From Federer Require Import GrassmannAbbreviations
  CubicalSkeletonParity CubicalSkeleton CubicalRetractionOrder
  CubicalRetraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalRetractionGeometry.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).
Implicit Types (x y c : X) (m : nat).

(** Source for [cubical_closed_cell]: the closed cube Clos W'(z) of
    Federer 4.2.6, p. 402: |x_i - z_i| <= 1 for even z_i and x_i = z_i
    for odd z_i. *)
Definition cubical_closed_cell c : set X :=
  [set x | forall i, if cubical_even (c i) then is_true (`|x i - c i| <= 1)
    else x i = c i].

Let lattice_parity m c i : cubical_lattice n m c ->
  cubical_even (c i) || cubical_odd (c i).
Proof.
move=> hc; have [hint _] := cubical_lattice_integer hc.
exact: cubical_int_parity (hint i).
Qed.

(** Source for [federer_4_2_6_geometric_vertex]: "If c in Z^n_(m+1),
    then W'(c) /\ W''_(n-m-1) = {c}", Federer 4.2.6, p. 402. *)
Theorem federer_4_2_6_geometric_vertex m c :
  (m < n)%N -> cubical_lattice n m.+1 c ->
  cubical_cell c `&` cubical_dual_skeleton n (n - m.+1) = [set c].
Proof.
move=> hm hc; have [hE _] := hc.
apply/seteqP; split=> x; last first.
  move=> ->; split; first exact: cubical_cell_centre.
  by rewrite federer_4_2_5_dual_skeleton /= subKn // hE.
move=> [hx]; rewrite federer_4_2_5_dual_skeleton /= subKn // => hd.
have hsub : [pred i | cubical_even (x i)] \subset
    [pred i | cubical_even (c i)].
  apply/fintype.subsetP=> i; rewrite !inE=> hxi.
  have := hx i; case he: (cubical_even (c i))=> // e.
  by move: hxi; rewrite e he.
have heq : #|[pred i | cubical_even (x i)]| =
    #|[pred i | cubical_even (c i)]|.
  by apply/eqP; rewrite eqn_leq subset_leq_card // hE.
have /subset_cardP /(_ hsub) hset := heq.
apply/ffunP=> i; have := hx i; case: ifP=> hci; last by [].
move=> hlt; have : i \in [pred i | cubical_even (x i)] by rewrite hset inE.
rewrite inE=> hxi; apply: cubical_even_near_eq=> //.
by apply: lt_trans hlt _; rewrite ltr1n.
Qed.

(** Source for [federer_4_2_6_geometric_description]: "for any x in
    W'(c) ~ {c}, sigma_m(x) in [Clos W'(c)] ~ W'(c) and x lies on the
    line segment from c to sigma_m(x)", Federer 4.2.6, p. 402, for
    c in Z^n_(m+1); x lies in the domain of sigma_m, and the segment
    parameter is u_m(x). *)
Theorem federer_4_2_6_geometric_description m c x :
  (m < n)%N -> cubical_lattice n m.+1 c -> cubical_cell c x -> x != c ->
  [/\ 0 < u m x, cubical_closed_cell c (sigma m x),
    ~ cubical_cell c (sigma m x) &
    exists2 t, 0 <= t <= 1 & x = (1 - t) *: c + t *: sigma m x].
Proof.
move=> hm hc hx hxc; have [hE hO] := hc.
pose z : X := [ffun i => if cubical_even (c i) then c i else c i - 1].
have hz : cubical_even_point z.
  move=> i; rewrite ffunE; case: ifP=> // he.
  have := lattice_parity i hc; rewrite he /= => ho.
  by rewrite -cubical_odd_shift.
have ha i : `|x i - z i| = if cubical_even (c i) then `|x i - c i| else 1.
  rewrite ffunE; have := hx i; case: ifP=> // _ ->.
  by rewrite opprB addrC subrK normr1.
have hlt1 i : cubical_even (c i) -> `|x i - c i| < 1.
  by move=> he; have := hx i; rewrite he.
have hclose i : `|x i - z i| <= 1.
  by rewrite ha; case: ifP=> [he|_]; [exact: ltW (hlt1 i he) | exact: lexx].
have hu : 0 < u m x.
  apply/(federer_4_2_6_weight_positive x hm)=> hd.
  have : (cubical_cell c `&` cubical_dual_skeleton n (n - m.+1)) x by [].
  rewrite federer_4_2_6_geometric_vertex // => /= e.
  by move: hxc; rewrite e eqxx.
pose a i := `|x i - z i|.
have hua : u m x = cubical_order_statistic a m.
  exact: federer_4_2_6_weight_lattice.
have [k hk] := cubical_order_statistic_entry a hm.
rewrite -hua in hk.
have hcardO : #|[pred i | ~~ cubical_even (c i)]| = (n - m.+1)%N.
  have h := cardC [pred i | cubical_even (c i)]; rewrite card_ord hE in h.
  by rewrite -[n in RHS]h addKn; apply: eq_card=> i; rewrite !inE.
have hkE : cubical_even (c k).
  apply: contraT=> hnk.
  have hk1 : u m x = 1 by rewrite hk /a ha (negbTE hnk).
  have hup := cubical_order_statistic_upper a hm; rewrite -hua hk1 in hup.
  have : (#|[pred i | (1 <= a i)%R]| <=
      #|[pred i | ~~ cubical_even (c i)]|)%N.
    apply: subset_leq_card; apply/fintype.subsetP=> i; rewrite !inE /a ha.
    case: ifP=> // he; by rewrite leNgt (hlt1 i he).
  rewrite hcardO=> h2; have := leq_trans hup h2; lia.
have hu1 : u m x < 1 by rewrite hk /a ha hkE; exact: hlt1.
have hle i : cubical_even (c i) -> `|x i - c i| <= u m x.
  move=> he; have hlow := cubical_order_statistic_lower a hm.
  rewrite -hua in hlow.
  have hsub : [pred j | (a j <= u m x)%R] \subset
      [pred j | cubical_even (c j)].
    apply/fintype.subsetP=> j; rewrite !inE /a ha; case: ifP=> // _.
    by rewrite leNgt hu1.
  have heq : #|[pred j | (a j <= u m x)%R]| =
      #|[pred j | cubical_even (c j)]|.
    by apply/eqP; rewrite eqn_leq subset_leq_card // hE.
  have /subset_cardP /(_ hsub) hset := heq.
  have : i \in [pred j | (a j <= u m x)%R] by rewrite hset inE.
  by rewrite inE /a ha he.
have hs i : sigma m x i =
    if cubical_even (c i) then c i + (x i - c i) / u m x else c i.
  rewrite (federer_4_2_6_retraction_lattice hz hclose hu).
  have /= := ha i; rewrite /z ffunE; case: ifP=> he.
  - move=> _; rewrite cubical_clamp_id //; rewrite -ler_norml normrM.
    by rewrite normfV (gtr0_norm hu) ler_pdivrMr // mul1r hle.
  - have hxi : x i = c i by have := hx i; rewrite he.
    rewrite hxi opprB addrC subrK=> _.
    have hu' : 0 < u m x <= 1 by rewrite hu (ltW hu1).
    by rewrite cubical_clamp_unit ?normr1 // subrK.
split=> //.
- move=> i; rewrite hs; case: ifP=> he; rewrite he //.
  rewrite [_ + _ - _]addrAC subrr add0r normrM normfV (gtr0_norm hu).
  by rewrite ler_pdivrMr // mul1r hle.
- move=> hcell; have := hcell k; rewrite hkE hs hkE.
  rewrite [_ + _ - _]addrAC subrr add0r.
  rewrite normrM normfV (gtr0_norm hu) ltr_pdivrMr // mul1r.
  by rewrite hk /a ha hkE ltxx.
- exists (u m x); first by rewrite (ltW hu) (ltW hu1).
  apply/ffunP=> i; rewrite 3!ffunE (hs i); case: ifP=> he.
  + by rewrite /GRing.scale /=; field; rewrite gt_eqF.
  + have hxi : x i = c i by have := hx i; rewrite he.
    by rewrite hxi /GRing.scale /= -mulrDl subrK mul1r.
Qed.

End CubicalRetractionGeometry.
