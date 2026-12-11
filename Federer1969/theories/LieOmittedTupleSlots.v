(** Federer (1969), 4.1.34, p. 394: the ordered
    omissions in the exterior-differential formula. Connect
    the actual tuple and its single replacement with
    the original double-omitted word, retaining every sign.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions.
From Federer Require Import TensorFamilyUP FamilyUpdate AlternatingForms
  AlternatingWords AlternatingFormNormBound CovectorProducts
  ExteriorDifferentialUP ExteriorOmittedTupleValues LieExteriorSlotSigns
  LieExteriorBracketCancellation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [lie_omission_enumeration]: the increasing
    original indices except i, in xi^(i), Federer
    4.1.34, p. 394, with the tuple convention
    already used in 4.1.6, p. 352. *)
Lemma lie_omission_enumeration p (i:'I_p.+1):
  [seq lift i k|k<-enum 'I_p]=[seq j<-enum 'I_p.+1|j!=i].
Proof.
have hTuple:[seq lift i k|k<-enum 'I_p]=
    val (exterior_omitted_tuple (ord_tuple p.+1) i).
  etransitivity; last exact (map_tnth_enum (exterior_omitted_tuple (ord_tuple p.+1) i)).
  apply:eq_map=>k;by rewrite /exterior_omitted_tuple tnth_mktuple tnth_ord_tuple.
pose t:=ord_tuple p.+1.
have hValues:val (exterior_omitted_tuple t i)=take i t++drop i.+1 t.
  have hi:(i<=p)%N by move:(ltn_ord i); rewrite ltnS.
  have hSize:size (take i t++drop i.+1 t)=p.
    rewrite size_cat size_take_min size_drop !size_tuple (minn_idPl (ltnW (ltn_ord i))) subSS.
    by rewrite addnC (subnK hi).
  apply (@eq_from_nth 'I_p.+1 i (val (exterior_omitted_tuple t i)) (take i t++drop i.+1 t)).
  - by rewrite size_tuple hSize.
  move=>k hk; rewrite size_tuple in hk.
  pose j:'I_p:=Ordinal hk.
  change (nth i (exterior_omitted_tuple t i) j=nth i (take i t++drop i.+1 t) j).
  rewrite -(tnth_nth i) /exterior_omitted_tuple tnth_mktuple (tnth_nth i).
  change (nth i t (bump i j)=nth i (take i t++drop i.+1 t) j).
  rewrite nth_cat size_take_min size_tuple (minn_idPl (ltnW (ltn_ord i))).
  case hji:(j<i)%N.
  - rewrite /bump leqNgt hji /= add0n.
    by rewrite nth_take.
  - have hij:(i<=j)%N by rewrite leqNgt hji.
    rewrite /bump hij /= add1n nth_drop.
    congr (nth i t _); by rewrite addSn (subnKC hij).
have hRemove:take i (enum 'I_p.+1)++drop i.+1 (enum 'I_p.+1)=
    rem i (enum 'I_p.+1).
  by rewrite remE index_enum_ord.
rewrite hTuple hValues /t hRemove
  (@rem_filter 'I_p.+1 i (enum 'I_p.+1) (enum_uniq _)).
by [].
Qed.

(** Source for [lie_omission_sum]: the single-field
    derivative sum ranges over every original j other
    than i, Federer 4.1.34, p. 394. *)
Lemma lie_omission_sum (K:fieldType) p (i:'I_p.+1) (F:'I_p.+1->K):
  \sum_(j | j!=i) F j=\sum_(k:'I_p) F (lift i k).
Proof.
transitivity (\sum_j if j==i then 0 else F j).
- rewrite big_mkcond;apply:eq_bigr=>j _;by case:(j==i).
- rewrite (bigD1_ord i) //= eqxx add0r.
  apply:eq_bigr=>k _;by rewrite eq_sym (negbTE (neq_lift i k)).
Qed.

(** Source for [lie_unique_replacement_front]: moving
    the replaced entry of an ordered word to the
    front gives its original position sign, by 1.3.1,
    p. 13, in the proof of 4.1.34, p. 394. *)
Lemma lie_unique_replacement_front (K:fieldType) (V:lmodType K)
    (I:eqType) p (psi:A_m V K^o p) (f:I->V) (s:seq I) j v:
  uniq s->j\in s->
  form_words psi [seq if k==j then v else f k|k<-s]=
    (-1:K)^+(index j s)*form_words psi
      (v::[seq f k|k<-s & k!=j]).
Proof.
move=>hUnique hMember.
have hReplacement:[seq if k==j then v else f k|k<-s]=
    [seq f k|k<-take (index j s) s]++v::
      [seq f k|k<-drop (index j s).+1 s].
  elim:s hUnique hMember=>[|a s IH] //= /andP[hFresh hUnique].
  case hAJ:(a==j).
  - move/eqP: hAJ => hAJ; subst a; move=> _.
    have hTail:[seq if k==j then v else f k|k<-s]=[seq f k|k<-s].
      apply/eq_in_map=>k hk.
      have hKJ:k!=j by apply/eqP=>hEq;move:hFresh;rewrite -hEq hk.
      by rewrite (negbTE hKJ).
    by rewrite /= ?eqxx /= ?drop0 ?take0 hTail.
  - rewrite inE eq_sym hAJ /= =>hMember.
    rewrite ?hAJ (IH hUnique hMember) /=.
    by [].
rewrite hReplacement lie_form_word_move_to_front.
have hTail:[seq f k|k<-take (index j s) s]++
      [seq f k|k<-drop (index j s).+1 s]=[seq f k|k<-s & k!=j].
  by rewrite -map_cat -remE (@rem_filter I j s hUnique).
have hIndexBound:(index j s<size s)%N by rewrite index_mem.
by rewrite hTail size_map (size_takel (ltnW hIndexBound)).
Qed.

(** Source for [lie_omitted_replaced_front]: after i is
    omitted, replacing its kth remaining vector and moving
    that vector to the front leaves exactly xi^(i,j),
    where j=lift i k, Federer 4.1.34, p. 394. *)
Lemma lie_omitted_replaced_front (K:fieldType) (V:lmodType K) p
    (psi:A_m V K^o p) (t:p.+1.-tuple V) (i:'I_p.+1) (k:'I_p) v:
  form_ordered_value psi
      (family_with (i:=k) [ffun q=>tnth t (lift i q)] v)=
    (-1:K)^+(val k)*form_words psi
      (v::lie_double_omitted_values t i (lift i k)).
Proof.
pose j:=lift i k.
pose s:=[seq l<-enum 'I_p.+1|l!=i].
have hEnumeration:s=[seq lift i q|q<-enum 'I_p].
  symmetry;exact:lie_omission_enumeration.
have hUnique:uniq s:=filter_uniq _ (enum_uniq _).
have hMember:j\in s.
  rewrite /s mem_filter mem_enum andbT /j eq_sym;exact:neq_lift.
have hIndex:index j s=val k.
  by rewrite hEnumeration /j (index_map (@lift_inj p.+1 i)) index_enum_ord.
have hLeft:form_ordered_value psi
      (family_with (i:=k) [ffun q=>tnth t (lift i q)] v)=
    form_words psi [seq if l==j then v else tnth t l|l<-s].
  rewrite /form_ordered_value pairing_e_lambda -form_wordsE.
  congr (form_words psi _).
  change ([seq (family_with (i:=k) [ffun q=>tnth t (lift i q)] v) q
            |q<-enum 'I_p]=[seq if l==j then v else tnth t l|l<-s]).
  rewrite hEnumeration.
  etransitivity;last exact (@map_comp 'I_p 'I_p.+1 V
    (fun l=>if l==j then v else tnth t l) (lift i) (enum 'I_p)).
  apply:eq_map=>q;rewrite /comp /j.
  case hQK:(q==k).
  - move/eqP:hQK=>->;by rewrite family_with_in eqxx.
  - have hLift:lift i q!=lift i k.
      apply/eqP=>hEq;have hEqQ:=lift_inj hEq.
      by move:hQK;rewrite hEqQ eqxx.
    have hKQ:k!=q by rewrite eq_sym hQK.
    by rewrite (negbTE hLift) family_with_out // ffunE.
rewrite hLeft (@lie_unique_replacement_front K V 'I_p.+1 p psi
  (tnth t) s j v hUnique hMember) hIndex.
congr (_*form_words psi (v::_)).
rewrite /s /lie_double_omitted_values -filter_predI.
congr [seq tnth t l|l<-_].
apply:eq_filter=>l;by rewrite /predI /= andbC.
Qed.

(** Source for [lie_signed_omitted_replaced_front]: the
    outer omission sign and the single replacement sign
    give the two ordered terms of the original bracket
    cancellation, Federer 4.1.34, p. 394. *)
Lemma lie_signed_omitted_replaced_front (K:fieldType) (V:lmodType K) p
    (psi:A_m V K^o p) (t:p.+1.-tuple V)
    (D:'I_p.+1->'I_p.+1->V) (i:'I_p.+1) (k:'I_p):
  (-1:K)^+(val i)*form_ordered_value psi
      (family_with (i:=k) [ffun q=>tnth t (lift i q)] (D i (lift i k)))=
    lie_reordered_slot_term psi t D i (lift i k).
Proof.
rewrite lie_omitted_replaced_front mulrA -exprD.
change ((-1:K)^+(val i+val k)*form_words psi
    (D i (lift i k)::lie_double_omitted_values t i (lift i k))=
  if (i<lift i k)%N then
    -((-1:K)^+(val i+val (lift i k)))*form_words psi
      (D i (lift i k)::lie_double_omitted_values t i (lift i k))
  else (-1:K)^+(val i+val (lift i k))*form_words psi
      (D i (lift i k)::lie_double_omitted_values t i (lift i k))).
case hIK:(i<=k)%N.
- have hValue:val (lift i k)=k.+1 by rewrite /lift /= /bump hIK add1n.
  have hIJ:(i<lift i k)%N by rewrite hValue ltnS.
  by rewrite hIJ hValue addnS exprS mulN1r opprK.
- have hValue:val (lift i k)=val k by rewrite /lift /= /bump hIK add0n.
  have hJI:(lift i k<i)%N by rewrite hValue ltnNge hIK.
  have hIJ:~~(i<lift i k)%N by rewrite -leqNgt;exact:ltnW hJI.
  by rewrite (negbTE hIJ) hValue.
Qed.
