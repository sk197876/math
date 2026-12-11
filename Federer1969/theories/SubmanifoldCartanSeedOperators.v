(** Federer (1969), 5.4.12, p. 634. The transported frame before
    orthonormalisation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import TensorUP Bilinear Hom AlgebraUP ModuleQuotient GrassmannSubspaces
  GrassmannAbbreviations EuclideanInnerProduct InnerProductUP InnerProductLaws InnerNorm HilbertFormCompactness
  AdjointLaws EuclideanAdjoint EuclideanEndomorphismAlgebra NormRegularity NormRegularityOperations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CartanSeedOperators.
Variables (R : realType) (n m k : nat).
Local Notation X := (R_n R n).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation ad := (@euclidean_adjoint R n).
Local Notation one := (alg_one A).

(** Source for [submanifold_cartan_seed_operators]: 5.4.12, p. 634,
    the first m tangent fields and the remaining normal fields.
    Supporting linear transport on the two summands of the reference
    plane decomposition. It is injective because the transported
    summands are both injective and perpendicular. *)
Lemma submanifold_cartan_seed_operators (U : X -> Prop) (Z : G X m)
    (p : A) (D E : X -> A) :
  alg_mul A p p=p ->
  (forall z, p z=z <-> grassmann_val Z z) ->
  (forall z, (one-p) z=z <-> forall y, grassmann_val Z y -> P z y=0) ->
  (forall x,U x -> cancel (D x) (E x) /\ cancel (E x) (D x)) ->
  (forall x,U x -> forall u v, P (E x u) (ad (D x) v) = P u v) ->
  (forall u, norm_class hN hN U (fun x=>E x u) k /\ norm_class hN hN U (fun x=>ad (D x) u) k) ->
  exists S : X -> A,
    (forall x,U x -> injective (S x)) /\
    (forall u,norm_class hN hN U (fun x=>S x u) k) /\
    forall x u, grassmann_val Z u -> S x u=E x u.
Proof.
move=> hp hpZ hqZ hInv hPair hClass.
pose q := one-p.
have hq z : q z = z-p z.
  change (hom_of_linear (linear_id X) z - p z = z-p z).
  by rewrite hom_of_linearE.
have hpp z : p (p z)=p z.
  have he := congr1 (fun H : A => H z) hp.
  by change (hom_comp p p z = p z) in he; rewrite hom_compE in he.
have hpq z : p (q z)=0.
  rewrite hq -[p _]hom_as_linearE linearB !hom_as_linearE.
  by rewrite hpp subrr.
have hqQ z : q (q z)=q z by rewrite hq hpq subr0.
pose S x := hom_comp (E x) p + hom_comp (ad (D x)) q.
have hS x z : S x z = E x (p z)+ad (D x) (q z).
  by rewrite /S hom_addE !hom_compE.
exists S; split.
- move=> x hx.
  have hZero z : S x z=0 -> z=0.
    rewrite hS=> hz.
    have hpz : grassmann_val Z (p z) := (hpZ (p z)).1 (hpp z).
    have hqz : P (q z) (p z)=0 := (hqZ (q z)).1 (hqQ z) (p z) hpz.
    have hOr := hPair x hx (p z) (q z).
    rewrite (inner_symmetric hP (p z)) hqz in hOr.
    have hSelf := congr1 (P (E x (p z))) hz.
    rewrite (bilDr (inner_bilinear hP)) hOr addr0 (bil0r (inner_bilinear hP)) in hSelf.
    have hE0 : E x (p z)=0.
      by apply/eqP; rewrite -(inner_self_eq0 hP) hSelf.
    have hN0 : ad (D x) (q z)=0 by move: hz; rewrite hE0 add0r.
    have hp0 : p z=0.
      apply: (can_inj (hInv x hx).2).
      rewrite hE0 -[E x 0]hom_as_linearE; exact: esym (linear0 (hom_as_linear (E x))).
    have hq0 : q z=0.
      apply: (can_inj (euclidean_adjoint_inverse (hInv x hx).2)).
      rewrite hN0 -[ad (D x) 0]hom_as_linearE.
      exact: esym (linear0 (hom_as_linear (ad (D x)))).
    by move: hq0; rewrite hq hp0 subr0.
  move=> u v huv; apply/eqP; rewrite -subr_eq0; apply/eqP; apply: hZero.
  by rewrite -[S x _]hom_as_linearE linearB !hom_as_linearE huv subrr.
split.
- move=> u.
  apply: (norm_class_domain_agreement _ (norm_class_add (hClass (p u)).1 (hClass (q u)).2)).
  by move=> x _; rewrite hS.
move=> x u hu; have hpu := (hpZ u).2 hu.
rewrite hS hq hpu subrr.
have hAd0 : ad (D x) 0=0.
  exact (linear0 (hom_as_linear (ad (D x)))).
by rewrite hAd0 addr0.
Qed.
End CartanSeedOperators.
