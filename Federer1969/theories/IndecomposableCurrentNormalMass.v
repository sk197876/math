(** Federer (1969), 4.2.25, p. 420: the normal mass N of 4.1.7,
    p. 358, on integral currents, and the relation
      N(T) = N(R) + N(T - R)
    of the definition of indecomposable currents.  Supporting file.

    N is subadditive and even, vanishes only at 0, and is finite on
    I_m(R^n) (4.1.24, p. 381).  On I_m(R^n) it is therefore
    represented by the real number [indecomposable_normal_mass].  The
    relation [indecomposable_part] T Q says that Q belongs to I_m(R^n)
    and N(T) = N(Q) + N(T - Q); it is transitive and symmetric under
    Q |-> T - Q.  The last lemma is the unit gap in degree zero:
    a nonzero member of I_0(R^n) has mass at least one (4.1.24,
    p. 381, R_0 = P_0). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet CurrentSpaces
  CurrentBoundary CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentMassZeroDetection CurrentVariationSubadditive CurrentSliceFlatLength
  ScalarRectangleBoxDensity NormalCurrentsUP CurrentNormalMass
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentInclusions TopologicalGroupUP
  IntegralCurrentUnionGroups RectifiableZeroPolyhedral
  FiniteIntegerPointMassGap IndecomposableCurrentStatement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurrentNormalMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation Rect p K T :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K T).

(** Source for [indecomposable_normal_mass]: the number N(T) of
    4.1.7, p. 358, as used in 4.2.25, p. 420; it is finite on
    I_m(R^n).  Definition: the real part of N(T). *)
Definition indecomposable_normal_mass p (T : C p) : R := fine (N p T).

Local Notation nm p T := (@indecomposable_normal_mass p T).

(** Source for [indecomposable_part]: Federer 4.2.25, p. 420, the
    condition "R in I_m(R^n) ... and N(T) = N(R) + N(T - R)" of the
    definition of indecomposable currents, with R written Q.
    Definition. *)
Definition indecomposable_part p (T Q : C p) : Prop :=
  integral p Q /\ N p T = (N p Q + N p (T - Q))%E.

(** Source for [indecomposable_normal_mass_add]: N(A + B) <= N(A) +
    N(B), from the subadditivity of M (4.1.7, p. 358) and the
    linearity of the boundary; used throughout 4.2.25, p. 420. *)
Lemma indecomposable_normal_mass_add p (A B : C p) :
  (N p (A + B) <= N p A + N p B)%E.
Proof.
case: p A B=> [|j] A B; first exact: current_mass_subadditive.
change (M j.+1 (A + B)%R + M j (bd j (A + B)%R) <=
  M j.+1 A + M j (bd j A) + (M j.+1 B + M j (bd j B)))%E.
rewrite (linD (hom_linear (@current_boundary R h2 n j Full hFull))).
rewrite addeACA.
exact: leeD (current_mass_subadditive A B) (current_mass_subadditive _ _).
Qed.

(** Source for [indecomposable_normal_mass_negate]: N(-A) = N(A),
    4.1.7, p. 358; used in 4.2.25, p. 420. *)
Lemma indecomposable_normal_mass_negate p (A : C p) : N p (- A) = N p A.
Proof.
case: p A=> [|j] A; first exact: current_mass_negate.
change ((M j.+1 (- A)%R + M j (bd j (- A)%R))%E =
  (M j.+1 A + M j (bd j A))%E).
have e : bd j (- A) = - bd j A.
  have hL := hom_linear (@current_boundary R h2 n j Full hFull).
  by rewrite -[- A]sub0r (linB hL) (lin0 hL) sub0r.
by rewrite e !current_mass_negate.
Qed.

(** Source for [indecomposable_normal_mass_zero]: N(0) = 0, 4.1.7,
    p. 358. *)
Lemma indecomposable_normal_mass_zero p : N p (0 : C p) = 0%E.
Proof.
case: p=> [|j]; first exact: (@current_mass_zero R h2 n 0%N Full hFull).
change ((M j.+1 0%R + M j (bd j 0%R))%E = 0%E).
rewrite (lin0 (hom_linear (@current_boundary R h2 n j Full hFull))).
by rewrite (@current_mass_zero R h2 n j.+1 Full hFull)
  (@current_mass_zero R h2 n j Full hFull) adde0.
Qed.

(** Source for [indecomposable_normal_mass_eq0]: N(A) = 0 implies
    A = 0, since M(A) <= N(A) and M is a norm, 4.1.7, p. 358. *)
Lemma indecomposable_normal_mass_eq0 p (A : C p) : N p A = 0%E -> A = 0.
Proof.
move=> h0; apply: current_mass_zero_implies_zero.
apply/eqP; rewrite eq_le current_mass_nonnegative andbT.
by rewrite -h0; exact: current_mass_le_normal_mass.
Qed.

(** Source for [indecomposable_normal_mass_finite]: N(A) < oo for A in
    I_m(R^n), since A and its boundary are rectifiable, 4.1.24,
    pp. 380-381. *)
Lemma indecomposable_normal_mass_finite p (A : C p) :
  integral p A -> (N p A < +oo)%E.
Proof.
case: p A=> [|j] A [K hA].
  exact: (@rectifiable_current_finite_mass R h2 n 0%N Full hFull K A hA).
have hA1 := @rectifiable_current_finite_mass R h2 n j.+1 Full hFull K A hA.1.
have hA2 := @rectifiable_current_finite_mass R h2 n j Full hFull K _ hA.2.
exact: lte_add_pinfty hA1 hA2.
Qed.

(** Source for [indecomposable_normal_mass_real]: on I_m(R^n) the
    number N(A) is the real number [indecomposable_normal_mass],
    4.1.7, p. 358. *)
Lemma indecomposable_normal_mass_real p (A : C p) :
  integral p A -> N p A = (nm p A)%:E.
Proof.
move=> hA; rewrite /indecomposable_normal_mass fineK //.
rewrite ge0_fin_numE; first exact: indecomposable_normal_mass_finite.
exact: current_normal_mass_nonnegative.
Qed.

(** Source for [indecomposable_normal_mass_ge0]: N(A) >= 0, 4.1.7,
    p. 358. *)
Lemma indecomposable_normal_mass_ge0 p (A : C p) : 0 <= nm p A.
Proof. exact: fine_ge0 (current_normal_mass_nonnegative _). Qed.

(** Source for [indecomposable_integral_add]: I_m(R^n) is an additive
    group, 4.1.24, p. 381. *)
Lemma indecomposable_integral_add p (A B : C p) :
  integral p A -> integral p B -> integral p (A + B).
Proof.
exact: (subgroup_mul (@integral_current_union_subgroup R h2 n p Full hFull)).
Qed.

(** Source for [indecomposable_integral_negate]: I_m(R^n) is an
    additive group, 4.1.24, p. 381. *)
Lemma indecomposable_integral_negate p (A : C p) :
  integral p A -> integral p (- A).
Proof.
exact: (subgroup_inv (@integral_current_union_subgroup R h2 n p Full hFull)).
Qed.

(** Source for [indecomposable_integral_sub]: I_m(R^n) is an additive
    group, 4.1.24, p. 381. *)
Lemma indecomposable_integral_sub p (A B : C p) :
  integral p A -> integral p B -> integral p (A - B).
Proof.
move=> hA hB; apply: indecomposable_integral_add=> //.
exact: indecomposable_integral_negate.
Qed.

(** Source for [indecomposable_integral_zero]: 0 belongs to I_m(R^n),
    4.1.24, p. 381. *)
Lemma indecomposable_integral_zero p : integral p (0 : C p).
Proof.
exact: (subgroup_unit (@integral_current_union_subgroup R h2 n p Full hFull)).
Qed.

(** Source for [indecomposable_integral_supported]: I_(m,K)(R^n) is
    contained in I_m(R^n), 4.1.24, p. 381. *)
Lemma indecomposable_integral_supported p (K : Index) (A : C p) :
  Integral p K A -> integral p A.
Proof. by move=> hA; exists K. Qed.

(** Source for [indecomposable_normal_mass_add_real]: N(A + B) <= N(A)
    + N(B) for A, B in I_m(R^n), 4.1.7, p. 358. *)
Lemma indecomposable_normal_mass_add_real p (A B : C p) :
  integral p A -> integral p B -> nm p (A + B) <= nm p A + nm p B.
Proof.
move=> hA hB.
have h := indecomposable_normal_mass_add A B.
rewrite (indecomposable_normal_mass_real hA)
  (indecomposable_normal_mass_real hB)
  (indecomposable_normal_mass_real (indecomposable_integral_add hA hB)) in h.
by rewrite -EFinD lee_fin in h.
Qed.

(** Source for [indecomposable_normal_mass_negate_real]: N(-A) = N(A),
    4.1.7, p. 358. *)
Lemma indecomposable_normal_mass_negate_real p (A : C p) :
  nm p (- A) = nm p A.
Proof. by rewrite /indecomposable_normal_mass indecomposable_normal_mass_negate.
Qed.

(** Source for [indecomposable_normal_mass_zero_real]: N(0) = 0, 4.1.7,
    p. 358. *)
Lemma indecomposable_normal_mass_zero_real p : nm p (0 : C p) = 0.
Proof. by rewrite /indecomposable_normal_mass indecomposable_normal_mass_zero.
Qed.

(** Source for [indecomposable_normal_mass_eq0_real]: N(A) = 0 implies
    A = 0 for A in I_m(R^n), 4.1.7, p. 358. *)
Lemma indecomposable_normal_mass_eq0_real p (A : C p) :
  integral p A -> nm p A = 0 -> A = 0.
Proof.
move=> hA h0; apply: indecomposable_normal_mass_eq0.
by rewrite (indecomposable_normal_mass_real hA) h0.
Qed.

(** Source for [indecomposable_normal_mass_gt0]: N(A) > 0 for a nonzero
    A in I_m(R^n), 4.1.7, p. 358. *)
Lemma indecomposable_normal_mass_gt0 p (A : C p) :
  integral p A -> A <> 0 -> 0 < nm p A.
Proof.
move=> hA hne; rewrite lt_neqAle indecomposable_normal_mass_ge0 andbT.
apply/eqP=> h0; apply: hne.
exact: indecomposable_normal_mass_eq0_real (esym h0).
Qed.

(** Source for [indecomposable_part_real]: the relation
    N(T) = N(Q) + N(T - Q) of 4.2.25, p. 420, in real numbers. *)
Lemma indecomposable_part_real p (T Q : C p) : integral p T ->
  indecomposable_part T Q <->
  integral p Q /\ nm p T = nm p Q + nm p (T - Q).
Proof.
move=> hT; split=> [[hQ e]|[hQ e]]; split=> //.
  have hD := indecomposable_integral_sub hT hQ.
  move: e; rewrite (indecomposable_normal_mass_real hT)
    (indecomposable_normal_mass_real hQ)
    (indecomposable_normal_mass_real hD) -EFinD.
  by case.
have hD := indecomposable_integral_sub hT hQ.
by rewrite (indecomposable_normal_mass_real hT)
  (indecomposable_normal_mass_real hQ)
  (indecomposable_normal_mass_real hD) -EFinD e.
Qed.

(** Source for [indecomposable_part_of_le]: since N is subadditive,
    N(T) >= N(Q) + N(T - Q) already gives the relation of 4.2.25,
    p. 420. *)
Lemma indecomposable_part_of_le p (T Q : C p) :
  integral p T -> integral p Q ->
  nm p Q + nm p (T - Q) <= nm p T -> indecomposable_part T Q.
Proof.
move=> hT hQ hle; apply/(indecomposable_part_real Q hT); split=> //.
have hD := indecomposable_integral_sub hT hQ.
have hge := indecomposable_normal_mass_add_real hQ hD.
rewrite addrC subrK in hge.
by apply/le_anti; rewrite hle hge.
Qed.

(** Source for [indecomposable_part_le]: N(Q) <= N(T) when
    N(T) = N(Q) + N(T - Q), 4.2.25, p. 420. *)
Lemma indecomposable_part_le p (T Q : C p) :
  integral p T -> indecomposable_part T Q -> nm p Q <= nm p T.
Proof.
move=> hT hP; have [_ e] := (indecomposable_part_real Q hT).1 hP.
by rewrite e lerDl indecomposable_normal_mass_ge0.
Qed.

(** Source for [indecomposable_part_complement]: if N(T) = N(Q) +
    N(T - Q), then also N(T) = N(T - Q) + N(T - (T - Q)), 4.2.25,
    p. 420. *)
Lemma indecomposable_part_complement p (T Q : C p) :
  integral p T -> indecomposable_part T Q -> indecomposable_part T (T - Q).
Proof.
move=> hT hP; have [hQ e] := (indecomposable_part_real Q hT).1 hP.
apply/(indecomposable_part_real (T - Q) hT); split.
  exact: indecomposable_integral_sub hT hQ.
have -> : T - (T - Q) = Q by rewrite opprB addrC subrK.
by rewrite e addrC.
Qed.

(** Source for [indecomposable_part_zero]: N(T) = N(0) + N(T - 0),
    4.2.25, p. 420. *)
Lemma indecomposable_part_zero p (T : C p) :
  integral p T -> indecomposable_part T 0.
Proof.
move=> hT; apply: indecomposable_part_of_le=> //.
  exact: indecomposable_integral_zero.
by rewrite indecomposable_normal_mass_zero_real subr0 add0r.
Qed.

(** Source for [indecomposable_part_self]: N(T) = N(T) + N(T - T),
    4.2.25, p. 420. *)
Lemma indecomposable_part_self p (T : C p) :
  integral p T -> indecomposable_part T T.
Proof.
move=> hT; apply: indecomposable_part_of_le=> //.
by rewrite subrr indecomposable_normal_mass_zero_real addr0.
Qed.

(** Source for [indecomposable_part_trans]: if N(T) = N(Q) + N(T - Q)
    and N(Q) = N(P) + N(Q - P), then N(T) = N(P) + N(T - P); the
    decomposition procedure of 4.2.25, p. 421, uses this. *)
Lemma indecomposable_part_trans p (T Q P : C p) :
  integral p T -> indecomposable_part T Q -> indecomposable_part Q P ->
  indecomposable_part T P.
Proof.
move=> hT hTQ hQP.
have [hQ eT] := (indecomposable_part_real Q hT).1 hTQ.
have [hP eQ] := (indecomposable_part_real P hQ).1 hQP.
apply: indecomposable_part_of_le=> //.
have hQP' := indecomposable_integral_sub hQ hP.
have hTQ' := indecomposable_integral_sub hT hQ.
have e : T - P = (Q - P) + (T - Q) by rewrite [RHS]addrC addrA subrK.
have h := indecomposable_normal_mass_add_real hQP' hTQ'.
rewrite -e in h.
by rewrite eT eQ; lra.
Qed.

(** Source for [indecomposable_not_iff]: Federer 4.2.25, p. 420: a
    member T of I_m(R^n) is not indecomposable if and only if some
    Q with Q != 0 != T - Q satisfies N(T) = N(Q) + N(T - Q). *)
Lemma indecomposable_not_iff p (T : C p) : integral p T ->
  ~ is_indecomposable_current T <->
  exists Q : C p, [/\ indecomposable_part T Q, Q <> 0 & T - Q <> 0].
Proof.
move=> hT; split.
  move=> hN; apply: contrapT=> hNo; apply: hN; split=> //.
  move=> [Q [hQ hQ0 hTQ e]]; apply: hNo; exists Q; split=> //.
by move=> [Q [[hQ e] hQ0 hTQ]] [_ hNo]; apply: hNo; exists Q; split.
Qed.

(** Source for [indecomposable_zero_degree_gap]: a nonzero member of
    I_(0,K)(R^n) = P_(0,K)(R^n) has mass at least one, 4.1.24,
    p. 381; used for m = 1 on p. 421 ("In case m = 1 the hypothesis
    implies boundary R = 0") and for m = 0 in the decomposition. *)
Lemma indecomposable_zero_degree_gap (K : Index) (A : C 0%N) :
  Rect 0%N K A -> (M 0%N A < 1%:E)%E -> A = 0.
Proof.
move=> hA hM.
have hP := (@rectifiable_zero_polyhedral_iff R h2 n Full hFull K A).1 hA.
exact: (@integral_polyhedral_zero_mass_gap R h2 n Full hFull K A hP hM).
Qed.
End IndecomposableCurrentNormalMass.
