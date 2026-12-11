(** Federer (1969), 4.3.8, p. 444: the pointwise multilinear algebra
    behind the computation in the proof of 4.3.8 (1),
      <[/\_m ap Dg] xi, q^# phi ^ p^# psi>
        = <xi, [/\^n ap Df](phi o f) ^ psi>,
    "because q o ap Dg(x) = ap Df(x) and p o ap Dg(x) = 1".
    Here the identity is proved for a linear map E (standing for a
    linear representative of ap Dg(x)) with q o E = L and p o E = 1,
    in the form
      <(/\_j E) xi, q^* a ^ p^* b> = <xi rf L^* a, b>,
    where xi rf alpha is the left interior multiplication of 1.5.1,
    p. 21 (Federer's xi restricted alpha).  Proof detail supplied:
    the characteristic identity of 1.5.1, the naturality of the
    interior multiplication (1.6.5) and the functoriality of the dual
    maps /\^m (1.4.1); Federer writes the identity without proof. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra.
From Federer Require Import SimpleVectors InteriorNaturality.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section SliceRectifiableAlgebra.
Variable K:fieldType.
Hypothesis h2:(1+1:K)!=0.
Variables X Y Z:lmodType K.

(** Source for [slice_rectifiable_dual_comp]: "/\^m (g o f) =
    (/\^m f) o (/\^m g)", the functoriality of the dual maps of
    Federer 1.4.1, pp. 17-18, used for q o ap Dg(x) = ap Df(x) in
    4.3.8, p. 444.  Supporting lemma (h is any linear map agreeing
    with g o f). *)
Lemma slice_rectifiable_dual_comp (f:{linear X->Z}) (g:{linear Z->Y})
    (h:{linear X->Y}) m (a:A_m Y K^o m):
  (forall v,g (f v)=h v)->A_m_dual f (A_m_dual g a)=A_m_dual h a.
Proof.
move=>hh;apply:form_ext=>t;rewrite !A_m_dualE;congr (a _).
by apply:eq_from_tnth=>i;rewrite !tnth_map hh.
Qed.

(** Source for [slice_rectifiable_dual_section]: "/\^m 1 = 1", Federer
    1.4.1, pp. 17-18, used for p o ap Dg(x) = 1 in 4.3.8, p. 444.
    Supporting lemma. *)
Lemma slice_rectifiable_dual_section (f:{linear X->Z})
    (g:{linear Z->X}) m (b:A_m X K^o m):
  (forall v,g (f v)=v)->A_m_dual f (A_m_dual g b)=b.
Proof.
move=>hh;apply:form_ext=>t;rewrite !A_m_dualE;congr (b _).
by apply:eq_from_tnth=>i;rewrite !tnth_map hh.
Qed.

(** Source for [slice_rectifiable_graph_pairing]: the last equality
    of the display in the proof of Federer 4.3.8 (1), p. 444,
    "<[/\_m ap Dg] xi, [q^# phi ^ p^# psi] o g> =
    <xi, [/\^n ap Df](phi o f) ^ psi> because q o ap Dg(x) = ap Df(x)
    and p o ap Dg(x) = 1", at one point, with the second side written
    <xi rf L^* a, b> by 1.5.1, p. 21.  Supporting lemma: E stands for
    a linear representative of ap Dg(x), L for one of ap Df(x). *)
Lemma slice_rectifiable_graph_pairing (L:{linear X->Y}) (E:{linear X->Z})
    (p:{linear Z->X}) (q:{linear Z->Y}) i j (hij:(i<=j)%N)
    (xi:exterior_power X j) (a:A_m Y K^o i) (b:A_m X K^o (j-i)):
  (forall v,q (E v)=L v)->(forall v,p (E v)=v)->
  pairing (exterior_power_map E j xi) (form_reindex (subnKC hij)
    (form_wedge h2 (scalar_bilinear K) (A_m_dual q a) (A_m_dual p b)))=
  pairing (left_interior h2 hij xi (A_m_dual L a)) b.
Proof.
move=>hq hp.
rewrite -left_interior_characteristic -left_interior_natural.
rewrite -A_m_dual_pairing (slice_rectifiable_dual_section _ hp).
by rewrite (slice_rectifiable_dual_comp _ hq).
Qed.
End SliceRectifiableAlgebra.
