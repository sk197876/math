(** Giusti (2003), Theorem 10.15, pp. 368–369. Identify fields
    of zero L2 seminorm to obtain the actual inner product. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Bilinear ModuleQuotient SubspaceCarrier
  MeasureUP TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpNormLaws
  FunctionLatticeSeminormUP InnerProductUP InnerNorm.
From Giusti2003 Require Import SquareIntegrablePairing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SquareIntegrableQuotient.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation F := (GRing.Lmodule.clone R (X -> R^o) _).
Local Notation two := ((2:R)%:E).
Local Notation W := (@giusti_ltwo_subspace R X mu hm).
Local Notation V := (subspace_space W).
Local Notation valF := (@subspace_val R F W).
Local Notation len f := (finite_total_scalar_lp_norm mu two (valF f)).
Local Notation pair := (@giusti_ltwo_pairing R X mu hm).
Local Notation hp := (@giusti_ltwo_pairing_bilinear R X mu hm).
Local Notation hl := (@finite_total_scalar_lp_norm_laws R X mu hm two).

Definition giusti_ltwo_null_subspace : subspace V.
Proof.
refine (@Subspace R V (fun f => len f = 0) _ _ _).
- rewrite linear0.
  have h2 : (1 <= two)%E by rewrite lee_fin ler1n.
  by rewrite /finite_total_scalar_lp_norm (@total_scalar_lp_norm_zero R X mu hm two h2).
- move=> f g hf hg.
  have hn := function_seminorm_nonnegative hl (subspace_valP (f+g)).
  have hh := function_seminorm_triangle hl (subspace_valP f) (subspace_valP g).
  have hAdd : (fun x => valF f x + valF g x) = valF (f+g) by rewrite linearD.
  rewrite hAdd hf hg addr0 in hh.
  by apply/eqP; rewrite eq_le hn hh.
- move=> c f hf.
  have hs := function_seminorm_scale hl c (subspace_valP f).
  have hScale : (fun x => c*valF f x) = valF (c*:f) by rewrite linearZ.
  by rewrite hScale hf mulr0 in hs.
Defined.

Local Notation Z := giusti_ltwo_null_subspace.
Local Notation Q := (@module_quotient R V Z).
Local Notation P := (@quotient_projection R V Z).
Local Notation Ps := (@quotient_projection_surjective R V Z).

Local Lemma giusti_ltwo_equal_left (f g h : V) : P f = P g -> pair f h = pair g h.
Proof.
move=> he.
have hZero : len (f-g) = 0 := (@quotient_projection_eq R V Z f g).1 he.
have hh := (@giusti_ltwo_pairing_integral R X mu hm (f-g) h).2.
rewrite hZero mul0r (bilBl hp) normr_le0 in hh.
by apply/eqP; rewrite -subr_eq0.
Qed.

Definition giusti_ltwo_quotient_pairing (f g : Q) : R^o := pair (repr f) (repr g).

Lemma giusti_ltwo_quotient_pairingE (f g : V) :
  giusti_ltwo_quotient_pairing (P f) (P g) = pair f g.
Proof.
rewrite /giusti_ltwo_quotient_pairing (giusti_ltwo_equal_left _ (Ps (P f))).
rewrite (@giusti_ltwo_pairing_symmetric R X mu hm f (repr (P g))).
rewrite (giusti_ltwo_equal_left _ (Ps (P g))).
exact: (@giusti_ltwo_pairing_symmetric R X mu hm g f).
Qed.

Theorem giusti_ltwo_quotient_inner_product : is_inner_product giusti_ltwo_quotient_pairing.
Proof.
constructor.
- split=> z c x y.
  + rewrite -[x]Ps -[y]Ps -[z]Ps -linearZ -linearD !giusti_ltwo_quotient_pairingE.
    exact: (hp.1 _ c _ _).
  + rewrite -[x]Ps -[y]Ps -[z]Ps -linearZ -linearD !giusti_ltwo_quotient_pairingE.
    exact: (hp.2 _ c _ _).
- move=> x y; rewrite -[x]Ps -[y]Ps !giusti_ltwo_quotient_pairingE.
  exact: (@giusti_ltwo_pairing_symmetric R X mu hm _ _).
- move=> x; rewrite -[x]Ps giusti_ltwo_quotient_pairingE
    (@giusti_ltwo_pairing_square R X mu hm).
  rewrite lt_neqAle (sqr_ge0 _) andbT eq_sym expf_eq0 /=.
  have hNull (f : V) : P f = 0 <-> len f = 0.
    rewrite -(linear0 P) (@quotient_projection_eq R V Z f 0) subr0.
    by [].
  have he : (len (repr x) == 0) = (P (repr x) == 0).
    apply/idP/idP.
    - move/eqP=> h; apply/eqP; exact: (hNull _).2 h.
    - move/eqP=> h; apply/eqP; exact: (hNull _).1 h.
  by rewrite he.
Qed.

Lemma giusti_ltwo_quotient_normE (f : V) :
  inner_norm giusti_ltwo_quotient_inner_product (P f) = len f.
Proof.
apply: (@inner_norm_value R Q giusti_ltwo_quotient_pairing
  giusti_ltwo_quotient_inner_product (P f) (len f)).
- exact: (@function_seminorm_nonnegative R X (total_scalar_lp mu two)
    (finite_total_scalar_lp_norm mu two) hl (valF f) (@subspace_valP R F W f)).
by rewrite giusti_ltwo_quotient_pairingE (@giusti_ltwo_pairing_square R X mu hm).
Qed.
End SquareIntegrableQuotient.
