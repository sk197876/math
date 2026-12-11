(** Allard (1972), proof of 6.1, pp. 456–457. Elementary facts on finite
    subsets Y of a metric space used in 6.1 and 6.2: the diameter of Y is
    attained by a pair of points of Y and is positive if Y has at least two
    elements; the set R^n ∩ {x : dist(x, Y) ≤ r} of the blueprint is the
    union of the closed balls B(y, r) with y ∈ Y; and the counting step of
    the proof of 6.1, which finds among ν disjoint open intervals one
    containing no value f(y) with y ∈ Y. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import MetricClosedBalls MetricDiameter MetricDiameterUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [allard_seq_max_exists]: a finite nonempty list of real
    numbers has a largest member. Supporting lemma. *)
Lemma allard_seq_max_exists (R : realDomainType) (s : seq R) :
  s != [::] -> exists2 m, m \in s & forall x, x \in s -> x <= m.
Proof.
elim: s=> [//|a s IH] _.
case: (eqVneq s [::])=> [->|s0].
  by exists a; [rewrite mem_head | move=> x; rewrite inE=> /eqP ->].
have [m ms mmax] := IH s0.
case: (lerP a m)=> am.
- exists m; first by rewrite inE ms orbT.
  by move=> x; rewrite inE=> /orP [/eqP ->|xs]; [exact: am | exact: mmax].
- exists a; first exact: mem_head.
  move=> x; rewrite inE=> /orP [/eqP ->|xs]; first exact: lexx.
  exact: le_trans (mmax x xs) (ltW am).
Qed.

Section AllardFiniteSetGeometry.
Variables (R : realType) (X : metricType R).

(** Source for [allard_finite_diameter]: diam Y of Allard 6.1(4), p. 456,
    for a finite set Y: Federer's diameter (2.10.1) as a real number.
    Definition. *)
Definition allard_finite_diameter (Y : {fset X}) : R :=
  fine (extended_metric_diameter [set` Y]).

(** Source for [allard_finite_neighbourhood]: the set
    R^n ∩ {x : dist(x, Y) ≤ r} of Allard 6.1(1), p. 456; for a finite set Y
    it is the union of the closed balls B(y, r) with y ∈ Y. Definition. *)
Definition allard_finite_neighbourhood (Y : {fset X}) (r : R) : set X :=
  [set x | exists2 y, y \in Y & metric_closed_ball y r x].

Local Notation diam := allard_finite_diameter.

(** Source for [allard_finite_diameter_spec]: the diameter of a finite
    set is finite, nonnegative and attained by a pair of its points, or
    zero for the empty set. Supporting lemma. *)
Lemma allard_finite_diameter_spec (Y : {fset X}) :
  [/\ extended_metric_diameter [set` Y] = (diam Y)%:E, 0 <= diam Y,
    forall y z, y \in Y -> z \in Y -> mdist y z <= diam Y &
    Y != fset0 -> exists y z, [/\ y \in Y, z \in Y & diam Y = mdist y z]].
Proof.
case: (eqVneq Y fset0)=> [->|Y0].
  have empty : [set` (fset0 : {fset X})] = set0 by apply/seteqP; split=> x.
  rewrite /diam empty extended_metric_diameter_empty /=.
  by split=> // y z; rewrite inE.
pose s := [seq mdist p.1 p.2 | p <- [seq (y, z) | y <- Y, z <- Y]].
have [y0 y0Y] : exists y, y \in Y.
  by case/fset0Pn: Y0=> y hy; exists y.
have s0 : s != [::].
  apply/eqP=> se; have : mdist y0 y0 \in s.
    by apply/mapP; exists (y0, y0)=> //; apply/allpairsP; exists (y0, y0).
  by rewrite se.
have [m ms mmax] := allard_seq_max_exists s0.
have upper y z : y \in Y -> z \in Y -> mdist y z <= m.
  move=> yY zY; apply: mmax; apply/mapP; exists (y, z)=> //.
  by apply/allpairsP; exists (y, z).
have [[y z] /allpairsP [[y' z'] [y'Y z'Y [-> ->]]] mE] := mapP ms.
have m0 : 0 <= m by rewrite mE; exact: mdist_ge0.
have spec : is_extended_metric_diameter [set` Y] m%:E.
  split.
  - by rewrite lee_fin.
  - by move=> a b ha hb; rewrite lee_fin; exact: upper.
  - move=> b _ hb; rewrite mE; exact: hb.
have dE := metric_diameter_unique (extended_metric_diameter_specification [set` Y]) spec.
have diamE : diam Y = m by rewrite /diam dE.
rewrite dE diamE; split=> //.
by move=> _; exists y', z'; split.
Qed.

(** Source for [allard_finite_diameter_upper]: |y − z| ≤ diam Y for
    y, z ∈ Y. Supporting lemma. *)
Lemma allard_finite_diameter_upper (Y : {fset X}) y z :
  y \in Y -> z \in Y -> mdist y z <= diam Y.
Proof. by have [_ _ h _] := allard_finite_diameter_spec Y; exact: h. Qed.

(** Source for [allard_finite_diameter_ge0]: diam Y ≥ 0. Supporting
    lemma. *)
Lemma allard_finite_diameter_ge0 (Y : {fset X}) : 0 <= diam Y.
Proof. by have [] := allard_finite_diameter_spec Y. Qed.

(** Source for [allard_finite_diameter_attained]: since Y is finite, there
    are ỹ, z̃ ∈ Y with diam Y = |ỹ − z̃|, proof of 6.1, p. 456. Supporting
    lemma. *)
Lemma allard_finite_diameter_attained (Y : {fset X}) :
  Y != fset0 -> exists y z, [/\ y \in Y, z \in Y & diam Y = mdist y z].
Proof. by have [_ _ _ h] := allard_finite_diameter_spec Y. Qed.

(** Source for [allard_finite_diameter_pos]: if Y has at least two
    elements, then diam Y > 0, proof of 6.1, p. 456. Supporting lemma. *)
Lemma allard_finite_diameter_pos (Y : {fset X}) : (2 <= #|` Y|)%N -> 0 < diam Y.
Proof.
move=> two.
have [y [yY Y1]] : exists y, y \in Y /\ (1 <= #|` (Y `\ y)%fset|)%N.
  have : Y != fset0 by rewrite -cardfs_gt0; exact: leq_trans two.
  case/fset0Pn=> y yY; exists y; split=> //.
  by rewrite (cardfsD1 y Y) yY add1n ltnS in two.
have : (Y `\ y)%fset != fset0 by rewrite -cardfs_gt0.
case/fset0Pn=> z /fsetD1P [zy zY].
by apply: lt_le_trans (allard_finite_diameter_upper zY yY); rewrite mdist_gt0.
Qed.

(** Source for [allard_finite_diameter_subset]: diam Y' ≤ diam Y for
    Y' ⊆ Y. Supporting lemma. *)
Lemma allard_finite_diameter_subset (Y' Y : {fset X}) :
  (Y' `<=` Y)%fset -> diam Y' <= diam Y.
Proof.
move=> sub; case: (eqVneq Y' fset0)=> [->|Y'0].
  have [_ h _ _] := allard_finite_diameter_spec fset0.
  by rewrite (_ : diam fset0 = 0) ?allard_finite_diameter_ge0 //;
    move: h; rewrite /diam (_ : [set` (fset0 : {fset X})] = set0)
      ?extended_metric_diameter_empty //; apply/seteqP; split=> x.
have [y [z [yY zY ->]]] := allard_finite_diameter_attained Y'0.
by apply: allard_finite_diameter_upper; apply: (fsubsetP sub).
Qed.

(** Source for [allard_finite_neighbourhood_ball]: B(y, r) ⊆
    {x : dist(x, Y) ≤ r} for y ∈ Y. Supporting lemma. *)
Lemma allard_finite_neighbourhood_ball (Y : {fset X}) (y : X) (r : R) :
  y \in Y -> metric_closed_ball y r `<=` allard_finite_neighbourhood Y r.
Proof. by move=> yY x hx; exists y. Qed.

(** Source for [allard_finite_neighbourhood_subset]: if Y' ⊆ Y and y ∈ Y,
    then {x : dist(x, Y') ≤ η} ⊆ B(y, η + diam Y), proof of 6.1, p. 457.
    Supporting lemma. *)
Lemma allard_finite_neighbourhood_subset (Y' Y : {fset X}) (y : X) (eta : R) :
  (Y' `<=` Y)%fset -> y \in Y ->
  allard_finite_neighbourhood Y' eta `<=` metric_closed_ball y (eta + diam Y).
Proof.
move=> sub yY x [z zY' hx].
have zY := fsubsetP sub z zY'.
rewrite /metric_closed_ball /= addrC.
apply: le_trans (metric_triangle y z x) _.
by apply: lerD; [exact: allard_finite_diameter_upper | exact: hx].
Qed.

(** Source for [allard_finite_neighbourhood_mono]: the neighbourhoods
    increase with the radius and with the set. Supporting lemma. *)
Lemma allard_finite_neighbourhood_mono (Y' Y : {fset X}) (r s : R) :
  (Y' `<=` Y)%fset -> r <= s ->
  allard_finite_neighbourhood Y' r `<=` allard_finite_neighbourhood Y s.
Proof.
move=> sub rs x [y yY' hx]; exists y; first exact: (fsubsetP sub).
exact: le_trans hx rs.
Qed.

End AllardFiniteSetGeometry.

(** Source for [allard_empty_interval]: proof of Allard 6.1, p. 456: the
    ν open intervals {s : 3(i − 1)σ < s < 3iσ}, i = 1, …, ν, are disjoint
    and contain neither f(ỹ) = 0 nor f(z̃) = 3νσ; since Y ∖ {ỹ, z̃} has at
    most ν − 1 elements, one of these intervals contains no f(y) with
    y ∈ Y. Supporting lemma. *)
Lemma allard_empty_interval (R : realType) (T : choiceType) (Y : {fset T}) (f : T -> R)
    (nu : nat) (sigma : R) (y0 z0 : T) :
  (0 < nu)%N -> 0 < sigma -> y0 \in Y -> z0 \in Y -> y0 != z0 -> (#|` Y| <= nu.+1)%N ->
  f y0 = 0 -> f z0 = 3 * nu%:R * sigma ->
  exists2 i : nat, (1 <= i <= nu)%N &
    forall y, y \in Y -> ~ (3 * (i.-1)%:R * sigma < f y < 3 * i%:R * sigma).
Proof.
move=> nu0 sigma0 y0Y z0Y y0z0 card fy0 fz0.
apply: contrapT=> none.
have hit i : (1 <= i <= nu)%N ->
    exists y, y \in Y /\ 3 * (i.-1)%:R * sigma < f y < 3 * i%:R * sigma.
  move=> irange; apply: contrapT=> no_y; apply: none; exists i=> // y yY hy.
  by apply: no_y; exists y.
pose g i := if pselect ((1 <= i <= nu)%N) is left irange
  then projT1 (cid (hit i irange)) else y0.
have gP i : (1 <= i <= nu)%N ->
    g i \in Y /\ 3 * (i.-1)%:R * sigma < f (g i) < 3 * i%:R * sigma.
  rewrite /g; case: pselect=> // irange _; exact: projT2 (cid (hit i irange)).
pose s := [seq g i | i <- iota 1 nu].
have iota_range i : i \in iota 1 nu -> (1 <= i <= nu)%N.
  by rewrite mem_iota add1n ltnS.
have three0 : (0 : R) <= 3 by lra.
have inj : {in iota 1 nu &, injective g}.
  move=> i j /iota_range ir /iota_range jr gij.
  have [_ /andP [li ui]] := gP i ir; have [_ /andP [lj uj]] := gP j jr.
  rewrite -gij in lj uj.
  case: (ltngtP i j)=> // [ij|ji].
  - have : (i <= j.-1)%N by rewrite -ltnS prednK //; case/andP: jr.
    rewrite -(ler_nat R)=> /(ler_wpM2l three0) /(ler_wpM2r (ltW sigma0)) le.
    by move: (lt_trans lj ui); rewrite ltNge le.
  - have : (j <= i.-1)%N by rewrite -ltnS prednK //; case/andP: ir.
    rewrite -(ler_nat R)=> /(ler_wpM2l three0) /(ler_wpM2r (ltW sigma0)) le.
    by move: (lt_trans li uj); rewrite ltNge le.
have uniq_s : uniq s by rewrite map_inj_in_uniq ?iota_uniq.
have sub_s : {subset s <= (Y `\` [fset y0; z0])%fset}.
  move=> x /mapP [i /iota_range ir ->].
  have [gY /andP [lo up]] := gP i ir.
  rewrite inE gY andbT !inE negb_or; apply/andP; split; apply/negP=> /eqP ge.
  - move: lo; rewrite ge fy0 ltNge; apply/negP/negPn.
    by apply: mulr_ge0; [exact: mulr_ge0 | exact: ltW].
  - move: up; rewrite ge fz0 ltNge; apply/negP/negPn.
    apply: ler_wpM2r; first exact: ltW.
    by apply: ler_wpM2l=> //; rewrite ler_nat; case/andP: ir.
have := uniq_leq_size uniq_s sub_s.
rewrite size_map size_iota cardfsDS; last first.
  by apply/fsubsetP=> x; rewrite !inE=> /orP [] /eqP ->.
rewrite cardfs2 y0z0 /=.
move=> le; have := leq_trans le (leq_sub2r 2 card).
by rewrite subSS subn1 leqNgt ltn_predL nu0.
Qed.
