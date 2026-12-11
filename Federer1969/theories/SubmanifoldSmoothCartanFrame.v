(** Federer (1969), 5.4.12, p. 634. A single smooth Cartan frame
    on a fixed straightening neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import TensorUP Bilinear Hom AlgebraUP ModuleQuotient
  GrassmannSubspaces GrassmannAbbreviations EuclideanInnerProduct
  EuclideanAdjoint InnerProductUP InnerProductLaws InnerNorm
  HilbertFormCompactness NormalConeUP TangentConeUP NormDifferentialUP
  NormDifferentialDirectional NormDiffeomorphismUP EuclideanSubmanifoldUP
  NormRegularity NormRegularityOperations EuclideanEndomorphismAlgebra
  EuclideanHomOperator OsculatingOrthogonalFrame FiniteBasisComparison
  FiniteSpans FiniteSpanTransfer FinitePrefixes FiniteIndependence
  LinearBasis OrthonormalisationUP OrthonormalFamilies PositiveGramSchmidtUP
  PositiveGramSchmidtUniqueness.
From Federer Require Import SubmanifoldCartanChartFields
  SubmanifoldCartanReferencePlane SubmanifoldCartanGramSchmidt
  SubmanifoldCartanOrthogonalFrames.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SmoothCartanFrame.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation A := (@euclidean_endomorphism_algebra R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation hON := (@euclidean_operator_norm_is_norm R n n).
Local Notation adj := (@euclidean_adjoint R n).
Local Notation ad := (@euclidean_endomorphism_adjoint R n).
Local Notation one := (alg_one A).
Local Notation mul := (alg_mul A).

(** Source for [submanifold_smooth_cartan_chart_fields]: 5.4.12,
    p. 634, the smooth tangent and normal fields before
    orthonormalisation. Uniqueness of the ordinary differential fixes
    the two derivative fields simultaneously for every order. *)
Lemma submanifold_smooth_cartan_chart_fields (B U V : set X) (a : X)
    (s t : X -> X) (Z : G X m) :
  (forall k, @is_submanifold_straightening R n m k B a U V s t Z) ->
  exists D E : X -> A,
    (forall v, norm_class_all_orders hN hN U (fun x => E (s x) v) /\
      norm_class_all_orders hN hN U (fun x => adj (D x) v)) /\
    (forall x,U x -> cancel (D x) (E (s x)) /\ cancel (E (s x)) (D x)) /\
    (forall x,U x -> forall u v, P (E (s x) u) (adj (D x) v) = P u v) /\
    forall x,U x -> B x -> forall v,
      norm_tangent_cone N B x v <->
        exists z : X, grassmann_val Z z /\ E (s x) z = v.
Proof.
move=> hC.
have [D [E [hD [hE [_ [hInv [hPair hSub]]]]]]] :=
  @submanifold_cartan_chart_fields R n m 0 B U V a s t Z (hC 1%N).
exists D, E; split; last first.
  split=> //; split=> // x hx hBx v.
  exact: (hSub x hx hBx v).1.
move=> v.
have hsV x (hx : U x) : V (s x) :=
  @norm_diffeomorphism_maps R X X N N hN hN U V s t 1%N
    (submanifold_straightening_diffeomorphism (hC 1%N)) x hx.
have hRegular k : norm_class hN hN U (fun x => E (s x) v) k /\
    norm_class hN hN U (fun x => adj (D x) v) k.
  have [D' [E' [hD' [hE' [hClass _]]]]] :=
    @submanifold_cartan_chart_fields R n m k B U V a s t Z (hC k.+1).
  split.
  - apply: (norm_class_domain_agreement _ (hClass v).1)=> x hx.
    have he := norm_differential_unique hN hN
      (hE' (s x) (hsV x hx)) (hE (s x) (hsV x hx)).
    by rewrite he.
  apply: (norm_class_domain_agreement _ (hClass v).2)=> x hx.
  have he := norm_differential_unique hN hN (hD' x hx) (hD x hx).
  by rewrite he.
by split=> k; [exact: (hRegular k).1 | exact: (hRegular k).2].
Qed.

(** Source for [submanifold_smooth_cartan_gram_schmidt]: 5.4.12,
    p. 634, the smooth orthonormal local frame. The uniqueness of the
    positive Gram–Schmidt recurrence gives the same frame at all orders. *)
Lemma submanifold_smooth_cartan_gram_schmidt (U : X -> Prop)
    (e : 'I_n -> X) (F : X -> 'I_n -> X) :
  (forall x,U x -> norm_domain_interior N U x) ->
  is_basis e -> orthonormal_family P e ->
  (forall x,U x -> finite_independent (F x)) ->
  (forall i,norm_class_all_orders hN hN U (fun x => F x i)) ->
  exists (G : X -> 'I_n -> X) (g : X -> A),
    norm_class_all_orders hN hON U g /\
    (forall x,U x -> is_positive_gram_schmidt hP (F x) (G x)) /\
    (forall x,U x -> euclidean_orthogonal_endomorphism (g x)) /\
    forall x i, g x (e i) = G x i.
Proof.
move=> hOpen he heO hF hFc.
have hEach k := @submanifold_cartan_gram_schmidt R n k U e F
  hOpen he heO hF (fun i => hFc i k).
have [G [g [_ [hRec [hgO hgE]]]]] := hEach 0%N.
exists G, g; split; last by split=> //; split.
move=> k.
have [G' [g' [hgC' [hRec' [_ hgE']]]]] := hEach k.
apply: (norm_class_domain_agreement _ hgC')=> x hx.
apply: hom_ext; apply: (basis_linear_ext he (hom_as_linear (g' x))
  (hom_as_linear (g x)))=> i.
rewrite !hom_as_linearE hgE' hgE.
exact: positive_gram_schmidt_unique (hRec' x hx) (hRec x hx) i.
Qed.

(** Source for [submanifold_smooth_cartan_chart_frame]: 5.4.12,
    p. 634, existence of a smooth Cartan frame on the ambient
    straightening neighbourhood. The positive recurrence preserves the
    initial span of the transported tangent columns. *)
Theorem submanifold_smooth_cartan_chart_frame (B U V : set X) (a : X)
    (s t : X -> X) (Z : G X m) :
  (forall k, @is_submanifold_straightening R n m k B a U V s t Z) ->
  exists (p : A) (g : X -> A),
    ad p = p /\ mul p p = p /\
    (forall z, p z = z <-> grassmann_val Z z) /\
    (forall z, (one-p) z = z <-> forall w, grassmann_val Z w -> P z w = 0) /\
    norm_class_all_orders hN hON U g /\
    (forall x,U x -> euclidean_orthogonal_endomorphism (g x)) /\
    forall x,U x -> B x -> forall y,
      norm_tangent_cone N B x y <-> exists z, p z = z /\ g x z = y.
Proof.
move=> hC.
have [hmn [e [he [heO hBasis]]]] := submanifold_cartan_reference_basis Z.
have [p [hpa [hpp [hpZ hqZ]]]] := submanifold_cartan_reference_projection Z.
have [D [E [hClass [hInv [hPair hTan]]]]] :=
  submanifold_smooth_cartan_chart_fields hC.
pose q := one-p.
have hq z : q z = z-p z.
  change (hom_of_linear (linear_id X) z - p z = z-p z).
  by rewrite hom_of_linearE.
have hpE z : p (p z) = p z.
  have heq := congr1 (fun T : A => T z) hpp.
  by change (hom_comp p p z = p z) in heq; rewrite hom_compE in heq.
have hqE z : q (q z) = q z.
  have hpq : p (q z) = 0.
    rewrite hq -[p _]hom_as_linearE linearB !hom_as_linearE hpE.
    exact: subrr.
  by rewrite hq hpq subr0.
pose S x := hom_comp (E (s x)) p + hom_comp (adj (D x)) q.
have hS x z : S x z = E (s x) (p z) + adj (D x) (q z).
  by rewrite /S hom_addE !hom_compE.
have hSi x (hx : U x) : injective (S x).
  have hZero z : S x z = 0 -> z = 0.
    rewrite hS=> hz.
    have hZ := (hpZ (p z)).1 (hpE z).
    have hO := (hqZ (q z)).1 (hqE z) _ hZ.
    have hB := hPair x hx (p z) (q z).
    rewrite (inner_symmetric hP (p z)) hO in hB.
    have heq := congr1 (P (E (s x) (p z))) hz.
    rewrite (bilDr (inner_bilinear hP)) hB addr0
      (bil0r (inner_bilinear hP)) in heq.
    have hE0 : E (s x) (p z) = 0.
      by apply/eqP; rewrite -(inner_self_eq0 hP) heq.
    have hD0 : adj (D x) (q z) = 0 by move: hz; rewrite hE0 add0r.
    have hp0 : p z = 0.
      apply: (can_inj (hInv x hx).2).
      rewrite hE0 -[E (s x) 0]hom_as_linearE linear0.
      by [].
    have hq0 : q z = 0.
      apply: (can_inj (euclidean_adjoint_inverse (hInv x hx).2)).
      by rewrite hD0 -[adj (D x) 0]hom_as_linearE linear0.
    by move: hq0; rewrite hq hp0 subr0.
  move=> u v huv; apply/eqP; rewrite -subr_eq0; apply/eqP; apply: hZero.
  by rewrite -[S x _]hom_as_linearE linearB !hom_as_linearE huv subrr.
have hSc u : norm_class_all_orders hN hN U (fun x => S x u).
  move=> k.
  have hs := norm_class_add ((hClass (p u)).1 k) ((hClass (q u)).2 k).
  apply: (norm_class_domain_agreement _ hs)=> x _.
  by rewrite hS.
have hSE x u : grassmann_val Z u -> S x u = E (s x) u.
  move=> hu; rewrite hS hq ((hpZ _).2 hu) subrr.
  by rewrite -[adj (D x) 0]hom_as_linearE linear0 addr0.
have hOpen x (hx : U x) : norm_domain_interior N U x.
  exact ((@norm_class_continuous R X X N N hN hN U s 0%N
    (norm_diffeomorphism_forward_class
      (submanifold_straightening_diffeomorphism (hC 0%N))) x hx).1).
have [G [g [hgc [hRec [hgO hgE]]]]] :=
  @submanifold_smooth_cartan_gram_schmidt U e (fun x i => S x (e i))
    hOpen he heO
    (fun x hx => finite_independent_map (hSi x hx)
      (finite_basis_independent he))
    (fun i => hSc (e i)).
have hImg (T : A) y :
    (exists z, grassmann_val Z z /\ T z = y) <->
    in_finite_span (family_prefix hmn (fun i => T (e i))) y.
  rewrite (cartan_linear_span_image T (family_prefix hmn e)).
  split.
  - move=> [z [hz <-]]; exists z; split=> //.
    exact: (hBasis z).1 hz.
  move=> [z [hz <-]]; exists z; split=> //.
  exact: (hBasis z).2 hz.
exists p, g; do 6!split=> //.
move=> x hx hBx y.
have hRecx := positive_gram_schmidt_orthonormalisation (hRec x hx).
have hPrefix := @orthonormalisation_prefix_span R X P n
  (fun i => S x (e i)) (G x) hRecx m hmn y.
have hGe : in_finite_span (family_prefix hmn (G x)) y <->
    in_finite_span (family_prefix hmn (fun i => g x (e i))) y.
  apply: finite_span_extensional=> i.
  exact: esym (hgE x (widen_ord hmn i)).
have hSeedEq : in_finite_span (family_prefix hmn (fun i => E (s x) (e i))) y <->
    in_finite_span (family_prefix hmn (fun i => S x (e i))) y.
  apply: finite_span_extensional=> i.
  apply: esym; apply: hSE; apply/(hBasis _).
  exists (fun j => (j == i)%:R).
  rewrite (bigD1 i) //= eqxx scale1r big1 ?addr0 // => j hj.
  by rewrite (negbTE hj) scale0r.
rewrite (hTan x hx hBx y) hImg hSeedEq hPrefix hGe -hImg.
split.
- move=> [z [hz <-]]; exists z; split=> //; exact: (hpZ z).2.
move=> [z [hz <-]]; exists z; split=> //; exact: (hpZ z).1.
Qed.
End SmoothCartanFrame.
