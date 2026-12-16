(** Kolasiński and Menne (2017), Lemma 3.1(3). The
    second fundamental form norm is measured on its
    tangent arguments. The two-block estimate in the proof
    uses the Pythagorean norm of the tangent and normal components. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerNormalization HilbertFormCompactness RealNormUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Lemma km_3_1_two_block_cauchy (R : realType) (a b c d s t : R) :
  0<=a -> 0<=b -> 0<=c -> 0<=d -> 0<=s -> 0<=t ->
  a^+2+b^+2=s^+2 -> c^+2+d^+2=t^+2 -> a*d+b*c<=s*t.
Proof.
move=> ha hb hc hd hs ht hS hT.
have hSum : 0<=a*d+b*c by rewrite addr_ge0 ?mulr_ge0.
have hST : 0<=s*t by rewrite mulr_ge0.
rewrite -(@ler_pXn2r _ 2) ?nnegrE // exprMn -hS -hT.
have he : (a^+2+b^+2)*(c^+2+d^+2)-(a*d+b*c)^+2=(a*c-b*d)^+2 by ring.
have h : 0<=(a*c-b*d)^+2 by rewrite sqr_ge0.
by move: h; rewrite -he subr_ge0.
Qed.

Section SecondFormNorm.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).

Definition km_3_1_second_form_norm (T : set X) (B : X -> X -> X) : \bar R :=
  ereal_sup [set r | r=0%E \/ exists u v,
    T u /\ T v /\ N u = 1 /\ N v = 1 /\ r=(N (B u v))%:E].

Lemma km_3_1_second_form_norm_nonnegative (T : set X) (B : X->X->X) :
  (0<=km_3_1_second_form_norm T B)%E.
Proof. apply: ereal_sup_ubound; by left. Qed.

Lemma km_3_1_second_form_norm_bound (T : set X) (B : X -> X -> X) (C : R) :
  T 0 -> (forall r u v, T u -> T v -> T (r*:u+v)) ->
  (forall u v, T u -> T v -> B u v=B v u) ->
  (forall r u v w, T u -> T v -> T w -> B (r*:u+v) w=r*:B u w+B v w) ->
  (km_3_1_second_form_norm T B<=C%:E)%E ->
  forall u v, T u -> T v -> N (B u v)<=C*(N u*N v).
Proof.
move=> h0 hSpan hSym hLin hC u v hu hv.
have hb0 w (hw:T w) : B 0 w=0.
  have he := hLin 1 0 0 w h0 h0 hw.
  rewrite scaler0 add0r scale1r in he.
  have h := congr1 (fun z:X=>z-B 0 w) he.
  rewrite /= subrr addrK in h; exact: esym h.
have hScale r x y (hx:T x) (hy:T y) : B (r*:x) y=r*:B x y.
  have h := hLin r x 0 y hx h0 hy.
  by rewrite !addr0 in h; rewrite (hb0 y hy) addr0 in h.
case: (eqVneq u 0) hu=> [->|hu0] hu.
- by rewrite (hb0 v hv) inner_norm0 mul0r mulr0 lexx.
case: (eqVneq v 0) hv=> [->|hv0] hv.
- by rewrite (hSym u 0 hu hv) (hb0 u hu) inner_norm0 !mulr0 lexx.
pose p := inner_normalize hP u.
pose q := inner_normalize hP v.
have hp : T p by rewrite /p /inner_normalize -[X in T X]addr0; exact: hSpan _ _ _ hu h0.
have hq : T q by rewrite /q /inner_normalize -[X in T X]addr0; exact: hSpan _ _ _ hv h0.
have hpN : N p = 1 := inner_normalize_norm hP hu0.
have hqN : N q = 1 := inner_normalize_norm hP hv0.
have hBp : N (B p q)<=C.
  rewrite -lee_fin; apply: le_trans _ hC.
  apply: ereal_sup_ubound; right; exists p,q; by repeat split.
have huE : N u*:p=u := inner_normalizeK hP hu0.
have hvE : N v*:q=v := inner_normalizeK hP hv0.
have hEq : B u v=(N u*N v)*:B p q.
  have he1 : B u v=N u*:B p v by rewrite -{1}huE (hScale _ _ _ hp hv).
  have he2 : B v p=N v*:B q p by rewrite -{1}hvE (hScale _ _ _ hq hp).
  by rewrite he1 (hSym p v hp hv) he2 (hSym q p hq hp) scalerA.
have hP0 : (0:R)<=N u*N v by rewrite mulr_ge0 ?inner_norm_nonnegative.
rewrite hEq (real_seminorm_scale (inner_norm_real_norm hP).1) (ger0_norm hP0) [C*_]mulrC.
have h := ler_wpM2l hP0 hBp.
exact h.
Qed.
End SecondFormNorm.
