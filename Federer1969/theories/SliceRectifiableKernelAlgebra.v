(** Federer (1969), 4.3.8 (3), p. 445: algebraic lemmas for the last
    conclusion of (3), "ker ap Df(x) is the vectorsubspace of R^nu
    associated with zeta(x) whenever zeta(x) != 0".

    Federer: "we choose c in R and orthonormal base vectors v_1, ...,
    v_m of Tan^m(H^m restricted W, x) so that v_1, ..., v_(m-n) span
    ker ap Df(x) and xi(x) = c v_1 ^ ... ^ v_m ... hence zeta(x) = +-c
    v_1 ^ ... ^ v_(m-n)".  The lemmas below supply the linear algebra
    behind the last step (recorded proof details).
    - slice_rectifiable_pullback_annihilator: for a linear map
      G = L o f, the n-covector phi = (/\^n G) Omega, Omega = DY_1 ^
      ... ^ DY_n, equals the product of the n one-covectors Y_j o G
      (1.6.4, p. 25); hence its associated space of covectors
      (1.6.3, p. 24) is their span (1.6.1, p. 23, through the
      isomorphism of 1.4.4), and the common kernel of that space is
      ker G, provided phi != 0.
    - slice_rectifiable_map_associated: for a nonzero image under
      /\_p f of a multiple of a product of p vectors, the associated
      space of the image is the image under f of the associated space
      (1.6.1: both are spans).
    - slice_rectifiable_scaled_product: a simple p-vector, and every
      0-vector, is a multiple of a product of p vectors (the second
      case covers the degree m-n = 0, where literal simplicity fails,
      SimpleZeroDegree.v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom ModuleQuotient GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ExteriorGrading ExteriorPowers
  ExteriorMaps FiniteExteriorPowers Bilinear ExteriorHomogeneousProducts
  ExteriorOperatorEstimate AlternatingForms AlternatingDual
  AssociatedSubspace SimpleElementary SimpleAdaptedBasis SimpleZeroDegree
  FiniteSpans OneFormIdentification OneFormLinear SimpleCovectors
  CovectorSimpleProducts CovectorProducts CovectorProductNaturality
  ExteriorDeterminant EuclideanScalarCoordinateMaps OneFormProducts
  ScalarCoefficients EuclideanCoordinateForms MapSliceBallForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section SliceRectifiableKernelAlgebra.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.

(** Source for [slice_rectifiable_reindex_associated]: the
    identification of the degree (k+n)-n with k in the definition of
    zeta, Federer 4.3.8, p. 444, does not change associated spaces
    (1.6.1, p. 23).  Supporting lemma. *)
Lemma slice_rectifiable_reindex_associated (V:lmodType R) p q (e:p=q)
    (z:exterior_power V p) v:
  FedererSimple.T (exterior_reindex e z) v<->FedererSimple.T z v.
Proof. by case:q/e. Qed.

(** Source for [slice_rectifiable_scaled_product]: "xi(x) = c v_1 ^
    ... ^ v_m", Federer 4.3.8, p. 445, with 1.6.1, p. 23: a simple
    p-vector, and every 0-vector (degree m-n = 0, where a nonzero
    scalar is not literally simple, SimpleZeroDegree.v), is a
    multiple of a product of p vectors.  Supporting lemma. *)
Lemma slice_rectifiable_scaled_product (V:lmodType R) p
    (y:exterior_power V p):
  simple y\/p=0%N->exists (c:R) (t:p.-tuple V),y=c*:e_lambda idfun t.
Proof.
case=>[[t ->]|e];first by exists 1,t;rewrite scale1r.
subst p;exists (exterior_zeroth_inverse V y),[tuple].
have e1 (a:R):a*:(1:R^o)=a by exact:mulr1.
rewrite empty_e_lambda -linearZ /= e1;exact/esym/exterior_zeroth_inverseK.
Qed.

(** Source for [slice_rectifiable_map_associated]: "v_1, ..., v_(m-n)
    span ker ap Df(x) ... hence zeta(x) = +-c v_1 ^ ... ^ v_(m-n)",
    Federer 4.3.8, p. 445, with 1.6.1, p. 23: the associated space
    of a nonzero product is the span of its factors, so that the
    associated space of a nonzero image under /\_p f is the image
    under f of the associated space.  Supporting lemma. *)
Lemma slice_rectifiable_map_associated (V W:lmodType R)
    (f:{linear V->W}) p (c:R) (t:p.-tuple V):
  exterior_power_map f p (c*:e_lambda idfun t)!=0->forall w,
  FedererSimple.T (exterior_power_map f p (c*:e_lambda idfun t)) w<->
  exists u,f u=w/\FedererSimple.T (c*:e_lambda idfun t) u.
Proof.
rewrite linearZZ exterior_map_indexed_product=>hz w.
have hc:c!=0 by apply/eqP=>h0;move:hz;rewrite h0 scale0r eqxx.
have hft:e_lambda (fun i=>f (idfun i)) t!=0.
  by apply/eqP=>h0;move:hz;rewrite h0 scaler0 eqxx.
have ht:e_lambda idfun t!=0.
  apply/eqP=>h0;move:hft.
  by rewrite -exterior_map_indexed_product h0 linear0 eqxx.
rewrite (propext (associated_scale_nonzero _ hc w)).
rewrite (propext (indexed_product_associated h2 hft w)).
split=>[[a ->]|[u [<-]]].
- exists (\sum_i a i*:tnth t i);split.
    by rewrite linear_sum;apply:eq_bigr=>i _;rewrite linearZZ.
  apply/(associated_scale_nonzero _ hc)/(indexed_product_associated h2 ht).
  by exists a.
- move=>/(associated_scale_nonzero _ hc)/(indexed_product_associated h2 ht).
  move=>[a ->];exists a.
  by rewrite linear_sum;apply:eq_bigr=>i _;rewrite linearZZ.
Qed.

Variable n:nat.
Local Notation Y:=(R_n R n).
Local Notation Omega:=(map_slice_volume_form h2 n).

(** Source for [slice_rectifiable_pullback_annihilator]: "v_1, ...,
    v_(m-n) span ker ap Df(x)", Federer 4.3.8, p. 445, with 1.6.3,
    p. 24, and 1.6.4, p. 25: for G = L o f the n-covector phi =
    (/\^n G) Omega is the product of the one-covectors Y_j o G, so
    that a vector u is annihilated by the covector space associated
    with phi exactly when G u = 0, if phi != 0.  Supporting lemma
    (proof detail supplied). *)
Lemma slice_rectifiable_pullback_annihilator (U V:lmodType R)
    (f:{linear U->V}) (L:Hom V Y):
  A_m_dual f (A_m_dual (hom_as_linear L) Omega)!=0->forall u,
  (forall a,covector_subspace h2
    (A_m_dual f (A_m_dual (hom_as_linear L) Omega)) a->a u=0)<->
  hom_as_linear L (f u)=0.
Proof.
move=>hphi u.
pose b i:=hom_comp (hom_comp (euclidean_scalar_coordinate_map i) L)
  (hom_of_linear f).
have hb i:A_m_dual f (A_m_dual (hom_as_linear L)
    (euclidean_coordinate_form i))=one_form (b i).
  apply:one_hom_injective;rewrite one_formK;apply:hom_ext=>w.
  have ht:map_tuple (hom_as_linear L) (map_tuple f [tuple w])=
    [tuple hom_as_linear L (f w)] by apply:val_inj.
  rewrite one_homE !A_m_dualE ht /euclidean_coordinate_form one_formE.
  by rewrite !hom_compE hom_of_linearE hom_as_linearE.
have hE:A_m_dual f (A_m_dual (hom_as_linear L) Omega)=
    one_forms_wedge h2 (scalar_bilinear R) 1 (fun i=>one_form (b i)).
  rewrite /map_slice_volume_form /omega_lambda !one_forms_wedge_natural.
  congr one_forms_wedge;apply:funext=>i.
  by rewrite -hb /= tnth_ord_tuple.
have hnz:e_lambda b (ord_tuple n)!=0.
  by move:hphi;rewrite hE -Omega_product Omega_m_nonzero.
have hspan a:covector_subspace h2
    (A_m_dual f (A_m_dual (hom_as_linear L) Omega)) a<->
    in_finite_span b a.
  rewrite hE -Omega_product.
  apply:(iff_trans (covector_associated_Omega h2 _ a)).
  apply:(iff_trans (indexed_product_associated h2 hnz a)).
  split=>[[c ->]|[c ->]];exists c;apply:eq_bigr=>i _;
    by rewrite tnth_ord_tuple.
split=>[ha|hLu a /hspan [c ->]].
- apply/ffunP=>i;rewrite ffunE.
  have hbi:in_finite_span b (b i).
    exists (fun j=>if j==i then 1 else 0).
    rewrite (bigD1 i) //= eqxx scale1r big1 ?addr0 // =>j /negPf ->.
    by rewrite scale0r.
  have:=ha (b i) ((hspan (b i)).2 hbi).
  by rewrite !hom_compE hom_of_linearE -hom_as_linearE.
- rewrite (big_morph (fun g:Hom U R^o=>g u) (fun g h=>hom_addE g h u)
    (@hom_zeroE R U R^o u)).
  apply:big1=>i _;rewrite hom_scaleE !hom_compE hom_of_linearE.
  by rewrite -hom_as_linearE hLu raddf0 scaler0.
Qed.

End SliceRectifiableKernelAlgebra.
