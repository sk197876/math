(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    finite prefixes of the disjoint compact
    chart images retain exact densities. Only the
    original characteristic laws of 2.2.14, p. 70,
    and finite sums are used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureUP MeasureSplit MeasureFiniteClosure TotalScalarCutoff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [rectifiable_chart_prefix]: the first N
    disjoint image pieces in the reduction of
    4.1.30, p. 388; N=0 is permitted. *)
Definition rectifiable_chart_prefix (X:Type) (A:nat->set X) N:set X:=
  [set x|exists i,(i<N)%N /\ A i x].

(** Source for [rectifiable_chart_prefix_zero]: the empty
    prefix in 4.1.30, p. 388, is
    the empty density carrier. *)
Lemma rectifiable_chart_prefix_zero (X:Type) (A:nat->set X):
  rectifiable_chart_prefix A 0=set0.
Proof.
apply/seteqP;split=>x;last by move=>[].
by move=>[i [hI _]];move:hI;rewrite ltn0.
Qed.

(** Source for [rectifiable_chart_prefix_successor]: adding one
    compact image piece to the finite prefix
    in 4.1.30, p. 388. *)
Lemma rectifiable_chart_prefix_successor (X:Type) (A:nat->set X) N:
  rectifiable_chart_prefix A N.+1=rectifiable_chart_prefix A N `|` A N.
Proof.
apply/seteqP;split=>x.
- move=>[i [hI hX]].
  move:hI;rewrite ltnS leq_eqVlt=>/orP [/eqP hEqual|hLess].
  + right;by rewrite -hEqual.
  + left;by exists i.
- move=>[[i [hI hX]]|hX].
  + exists i;split;first exact:ltn_trans hI (ltnSn N);exact:hX.
  + exists N;split;first exact:ltnSn;exact:hX.
Qed.

(** Source for [rectifiable_chart_prefix_increasing]: the original
    compact image prefixes increase, supporting the L1
    limit in 4.1.30, p. 388. *)
Lemma rectifiable_chart_prefix_increasing (X:Type) (A:nat->set X) i j:
  (i<=j)%N->rectifiable_chart_prefix A i `<=` rectifiable_chart_prefix A j.
Proof.
move=>hIJ x [k [hK hX]];exists k;split;first exact:leq_trans hK hIJ;exact:hX.
Qed.

(** Source for [rectifiable_chart_prefix_measurable]: a finite
    union of the original measurable chart images
    remains measurable, 4.1.30, p. 388,
    by 2.1.3, pp. 54–55. *)
Lemma rectifiable_chart_prefix_measurable (R:realType) (X:choiceType)
    (mu:set X->\bar R) (hMu:is_measure mu) (A:nat->set X):
  (forall i,measure_measurable mu (A i))->
  forall N,measure_measurable mu (rectifiable_chart_prefix A N).
Proof.
move=>hA;elim=>[|N hN].
- rewrite rectifiable_chart_prefix_zero;exact:measure_measurable_empty hMu.
- rewrite (@rectifiable_chart_prefix_successor X A N).
  exact: (@measure_measurable_union R X mu hMu (rectifiable_chart_prefix A N) (A N) hN (hA N)).
Qed.

(** Source for [rectifiable_chart_prefix_vector_on]: at a point
    covered by one of the first N disjoint
    charts, its finite density sum is the
    original xi, in 4.1.30, p. 388. *)
Lemma rectifiable_chart_prefix_vector_on (R:realType) (X:choiceType)
    (V:lmodType R) (A:nat->set X) (xi:X->V):
  (forall i j,i!=j->forall x,A i x->A j x->False)->
  forall N x,rectifiable_chart_prefix A N x->
    \sum_(i:'I_N) @CharacteristicFunction.value R X (A i) x*:xi x=xi x.
Proof.
move=>hDisjoint N x [i [hI hX]].
pose o:'I_N:=Ordinal hI.
have hOthers:(\sum_(j:'I_N|j!=o) @CharacteristicFunction.value R X (A j) x*:xi x)=0.
  apply:big1=>j hJ.
  have hJI:(j:nat)!=i.
    apply/eqP=>hEqual.
    have hOrdinal:j=o by apply:val_inj;exact:hEqual.
    by move:hJ;rewrite hOrdinal eqxx.
  have hOff:~A j x.
    move=>hJX;exact:(@hDisjoint (j:nat) i hJI x hJX hX).
  by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X (A j)) hOff) scale0r.
rewrite (bigD1 o (erefl true)) /= hOthers addr0.
by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X (A i)) hX) scale1r.
Qed.

(** Source for [rectifiable_chart_prefix_vector_off]: a point
    outside the first N image pieces has
    zero prefix density, in 4.1.30, p. 388. *)
Lemma rectifiable_chart_prefix_vector_off (R:realType) (X:choiceType)
    (V:lmodType R) (A:nat->set X) (xi:X->V) N x:
  ~rectifiable_chart_prefix A N x->
  \sum_(i:'I_N) @CharacteristicFunction.value R X (A i) x*:xi x=0.
Proof.
move=>hOutside;apply:big1=>i _.
have hOff:~A i x.
  move=>hX;apply:hOutside;exists (i:nat);split;first exact:ltn_ord;exact:hX.
by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X (A i)) hOff) scale0r.
Qed.

(** Source for [rectifiable_chart_prefix_residual_norm]: the mass
    integrand of the remaining density is exactly
    the original mass outside the finite chart
    union, in 4.1.30, p. 388. *)
Theorem rectifiable_chart_prefix_residual_norm (R:realType) (X:choiceType)
    (V:lmodType R) (N:V->R) (hN:is_real_seminorm N)
    (A:nat->set X) (xi:X->V):
  (forall i j,i!=j->forall x,A i x->A j x->False)->
  forall k x,N (xi x-\sum_(i:'I_k) @CharacteristicFunction.value R X (A i) x*:xi x)=
    total_scalar_cutoff (~` rectifiable_chart_prefix A k) (fun y=>N (xi y)) x.
Proof.
move=>hDisjoint k x.
case:(pselect (rectifiable_chart_prefix A k x))=>hX.
- have hOff:~(~` rectifiable_chart_prefix A k) x by move=>h;exact:h hX.
  by rewrite (@rectifiable_chart_prefix_vector_on R X V A xi hDisjoint k x hX) subrr
    (real_seminorm_zero hN) (total_scalar_cutoff_off _ hOff).
- by rewrite (@rectifiable_chart_prefix_vector_off R X V A xi k x hX) subr0
    (@total_scalar_cutoff_on R X (~` rectifiable_chart_prefix A k)
      (fun y => N (xi y)) x hX).
Qed.
