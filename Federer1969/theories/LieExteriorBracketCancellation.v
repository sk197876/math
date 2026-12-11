(** Federer (1969), 4.1.34, p. 394: algebraic
    cancellation of the two ordered derivative terms
    for every unordered pair of vector-field slots.
    Ordered double omissions retain their original order.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions ring.
From Federer Require Import Hom Bilinear AlternatingForms AlternatingWords.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [lie_off_diagonal_pair_sum]: pair the
    (i,j) and (j,i) terms in the original double sum
    in Federer 4.1.34, p. 394. Empty sums are retained. *)
Lemma lie_off_diagonal_pair_sum (K:fieldType) N
    (F:'I_N->'I_N->K):
  \sum_(i:'I_N) \sum_(j:'I_N | j!=i) F i j=
    \sum_(i:'I_N) \sum_(j:'I_N | (i<j)%N) (F i j+F j i).
Proof.
have hSplit (i:'I_N) : \sum_(j:'I_N | j!=i) F i j=
    \sum_(j:'I_N) (if (i<j)%N then F i j else 0)+
    \sum_(j:'I_N) (if (j<i)%N then F i j else 0).
  rewrite big_mkcond -big_split /=;apply:eq_bigr=>j _.
  case hij:(i<j)%N;case hji:(j<i)%N.
  - by have h:=ltn_trans hij hji;rewrite ltnn in h.
  - have hNe:j!=i by apply/eqP=>hEq;move:hij;rewrite hEq ltnn.
    by rewrite hNe addr0.
  - have hNe:j!=i by apply/eqP=>hEq;move:hji;rewrite hEq ltnn.
    by rewrite hNe add0r.
  - have hEq:i=j.
      apply:val_inj;apply/eqP;rewrite eqn_leq;apply/andP;split.
      * by rewrite leqNgt hji.
      * by rewrite leqNgt hij.
    by rewrite hEq eqxx add0r.
have hSwap :
    (\sum_(i:'I_N) \sum_(j:'I_N) (if (j<i)%N then F i j else 0)) =
    (\sum_(i:'I_N) \sum_(j:'I_N) (if (i<j)%N then F j i else 0)).
  by rewrite exchange_big.
under [LHS]eq_bigr do rewrite hSplit.
rewrite big_split hSwap -big_split /=.
apply:eq_bigr=>i _;rewrite -big_split /= [RHS]big_mkcond.
apply:eq_bigr=>j _;by case:(i<j)%N;rewrite ?addr0.
Qed.

Section LieExteriorBracketCancellation.
Variable K:fieldType.
Variable V:lmodType K.
Variables p N:nat.
Variable psi:A_m V K^o p.
Variable a:N.-tuple V.

(** Source for [lie_double_omitted_values]: the original
    increasing slot order after omitting both i and j,
    in xi^(i,j), Federer 4.1.34, p. 394. *)
Definition lie_double_omitted_values (i j:'I_N):seq V:=
  [seq tnth a k|k<-enum 'I_N & (k!=i)&&(k!=j)].

(** Source for [lie_double_omitted_values_symmetry]: omitting
    i,j or j,i leaves the same ordered list, supporting
    the double-bracket sum of 4.1.34, p. 394. *)
Lemma lie_double_omitted_values_symmetry i j:
  lie_double_omitted_values i j=lie_double_omitted_values j i.
Proof.
rewrite /lie_double_omitted_values;congr [seq tnth a k|k<-_].
apply:eq_filter=>k;exact:andbC.
Qed.

(** Source for [lie_bracket_front_linear]: the front bracket
    slot is linear, by the original form multilinearity
    of 1.4.1, pp. 16–17, used in 4.1.34, p. 394. *)
Lemma lie_bracket_front_linear i j:
  linear (fun v:V=>form_words psi (v::lie_double_omitted_values i j)).
Proof. exact:(@form_words_multilinear K V K^o p psi [::]
  (lie_double_omitted_values i j)). Qed.

(** Source for [lie_bracket_front_map]: the original form
    evaluated on the bracket followed by its ordered double
    omission, supporting Federer 4.1.34, p. 394. *)
Definition lie_bracket_front_map i j:Hom V K^o:=
  @HomMap K V K^o (fun v=>form_words psi (v::lie_double_omitted_values i j))
    (introT (asboolP _) (lie_bracket_front_linear i j)).

(** Source for [lie_bracket_front_symmetry]: this front-slot
    functional has the same ordered omitted tail for either
    ordering of the deleted indices, Federer 4.1.34, p. 394. *)
Lemma lie_bracket_front_symmetry i j:
  lie_bracket_front_map i j=lie_bracket_front_map j i.
Proof.
apply:hom_ext=>v;change (form_words psi (v::lie_double_omitted_values i j)=
  form_words psi (v::lie_double_omitted_values j i)).
by rewrite lie_double_omitted_values_symmetry.
Qed.

Variable D:'I_N->'I_N->V.
Local Notation bracket i j:=(D i j-D j i).
Local Notation sign i j:=((-1:K)^+(val i+val j)).

(** Source for [lie_reordered_slot_term]: the two signs
    after moving a differentiated argument to the front.
    For i<j its original position is j-1; for j<i
    it is j. These are the signs in the cancellation
    argument for Federer 4.1.34, p. 394. *)
Definition lie_reordered_slot_term (i j:'I_N):K:=
  if (i<j)%N then -sign i j*lie_bracket_front_map i j (D i j)
  else sign i j*lie_bracket_front_map i j (D i j).

(** Source for [lie_exterior_bracket_cancellation]: the
    paired slot derivatives cancel the complete signed
    Lie-bracket sum in Federer 4.1.34, p. 394. The
    remaining directional sum is therefore precisely d psi.
    No positive degree or nonempty index is assumed. *)
Theorem lie_exterior_bracket_cancellation:
  (\sum_(i:'I_N) \sum_(j:'I_N | j!=i) lie_reordered_slot_term i j)+
  (\sum_(i:'I_N) \sum_(j:'I_N | (i<j)%N)
    sign i j*lie_bracket_front_map i j (bracket i j))=0.
Proof.
rewrite lie_off_diagonal_pair_sum -big_split /=.
apply:big1=>i _;rewrite -big_split /=;apply:big1=>j hij.
change ((lie_reordered_slot_term i j + lie_reordered_slot_term j i) +
  sign i j * lie_bracket_front_map i j (bracket i j) = 0).
have hji:~~(j<i)%N by rewrite -leqNgt;exact:ltnW hij.
rewrite /lie_reordered_slot_term hij (negbTE hji)
  (lie_bracket_front_symmetry j i) addnC (linB (hom_linear (lie_bracket_front_map i j))).
ring.
Qed.
End LieExteriorBracketCancellation.
