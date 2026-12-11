(** Federer (1969), 4.1.33, p. 394: the pointwise
    complementary duality/Hodge pairing identity. Reuse the
    original 1.7.8 pairing theorem with its published sign
    correction.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions reals.
From Federer Require Import ExteriorDeterminant
  Hom TensorUP Bilinear GrassmannAbbreviations
  FiniteCoordinates CoordinateProjection EuclideanInnerProduct EuclideanCoordinateForms
  EuclideanScalarCoordinateMaps InnerProductUP InnerPolarity InnerExterior
  InnerExteriorPositivity ExteriorGrading ExteriorIndices FiniteExteriorPowers
  ExteriorHomogeneousProducts AlternatingForms AlternatingPairing OneFormIdentification
  CovectorProducts DualityMaps CurrentDualityCoefficients HodgeMaps
  HodgePairing HodgeMixedPairing HodgeSignedDuality EuclideanStiefelInnerSplitting
  ExteriorFrameUnitNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [current_coordinate_polarity]: the original
    standard coordinate covectors are the inner-product
    polarities of the standard basis, by 1.7.1, p. 28,
    used by the 1.7.8 argument in 4.1.33, p. 394. *)
Lemma current_coordinate_polarity (R:realType) n (i:'I_n) :
  @euclidean_coordinate_form R n i=
    inner_polarity (@euclidean_inner_productP R n) (@coordinate_basis R n i).
Proof.
apply: form_ext=>/tupleP [x t]; rewrite (tuple0 t).
by rewrite /euclidean_coordinate_form one_formE inner_polarityE
  euclidean_inner_basis /euclidean_scalar_coordinate_map.
Qed.



(** Source for [current_hodge_duality_pairing]: the resulting
    pointwise equality in Federer 4.1.33,
    p. 394. Pairing tau with D_(n-m) eta equals
    the Euclidean inner product of eta with star tau.
    Equal complementary degrees are identified explicitly.
    Dimension zero and m=0 are included. *)
Theorem current_hodge_duality_pairing (R:realType) (h2:(1+1:R)!=0)
    n m (hm:(m<=n)%N) (tau:exterior_power (R_n R n) m)
    (eta:exterior_power (R_n R n) (n-m)) :
  pairing tau (form_reindex (subKn hm)
    (@current_duality_lower_coefficient R h2 n (n-m) (leq_subr m n) eta))=
  exterior_inner_form h2 (@euclidean_inner_productP R n) eta
    (hodge_vector h2 (@euclidean_inner_productP R n)
      (e_lambda (@coordinate_basis R n) (val (Lambda_top n))) hm tau).
Proof.
pose X:=R_n R n.
pose hB:=@euclidean_inner_productP R n.
pose e:=@coordinate_basis R n.
pose top:=e_lambda e (val (Lambda_top n)).
pose s:=(-1:R)^+(m*(n-m)).
have hOmega:(fun i=>inner_polarity hB (e i))=@euclidean_coordinate_form R n.
  apply:funext=>i;exact:(esym (@current_coordinate_polarity R n i)).
have hSigned:=@hodge_polarity_signed_duality R h2 X
  (@euclidean_inner_product R n) hB n e (@coordinate_basisP R n)
  (@euclidean_coordinate_orthonormal_family R n) (n-m) (leq_subr m n) eta.
have hExponent:((n-m)*(n-(n-m))=m*(n-m))%N by rewrite (subKn hm) mulnC.
rewrite hOmega hExponent in hSigned.
have hUnit:=@euclidean_top_product_unit_norm R h2 n.
have hMixed:=@hodge_mixed_pairing R h2 X (@euclidean_inner_product R n) hB
  n e (@coordinate_basisP R n) top hUnit m hm tau (inner_exterior_form h2 hB eta).
rewrite hodge_polarity_diagram hSigned linearZ (bilZr (@pairing_bilinear R X R^o m)) /=
  in hMixed.
have hSquare:s*s = 1 by rewrite /s -exprMn mulrNN mul1r expr1n.
have hCancel:=congr1 (fun a:R=>s*a) hMixed.
change (s*(s*pairing tau (form_reindex (subKn hm)
  (@current_duality_lower_coefficient R h2 n (n-m) (leq_subr m n) eta)))=
  s*(s*exterior_inner_form h2 hB
    (hodge_vector h2 hB top hm tau) eta)) in hCancel.
rewrite !mulrA hSquare !mul1r in hCancel.
rewrite (exterior_inner_symmetric h2 hB eta
  (hodge_vector h2 hB top hm tau)).
exact:hCancel.
Qed.

(** Source for [current_hodge_duality_pairing_steps]: the three pointwise
    equalities following the first display of 4.1.33, p. 394. Applying
    the Hodge star to both entries preserves the pairing. The resulting
    pairing equals evaluation against the polarity of eta, hence the
    exterior inner product of star tau and eta. *)
Corollary current_hodge_duality_pairing_steps (R : realType)
    (h2 : (1+1:R)!=0) n m (hm : (m<=n)%N)
    (tau : exterior_power (R_n R n) m) (eta : exterior_power (R_n R n) (n-m)) :
  let hB := @euclidean_inner_productP R n in
  let top := e_lambda (@coordinate_basis R n) (val (Lambda_top n)) in
  let Deta := form_reindex (subKn hm)
    (@current_duality_lower_coefficient R h2 n (n-m) (leq_subr m n) eta) in
  let starTau := hodge_vector h2 hB top hm tau in
  let starDeta := hodge_covector h2 hB top hm Deta in
  let polarEta := inner_exterior_form h2 hB eta in
  pairing tau Deta = pairing starTau starDeta /\
  pairing starTau starDeta = pairing starTau polarEta /\
  pairing starTau polarEta = exterior_inner_form h2 hB starTau eta.
Proof.
move=> hB top Deta starTau starDeta polarEta.
have hStar : pairing starTau starDeta = pairing tau Deta :=
  @hodge_pairing R h2 (R_n R n) (@euclidean_inner_product R n) hB n
    (@coordinate_basis R n) (@coordinate_basisP R n) top
    (@euclidean_top_product_unit_norm R h2 n) m hm tau Deta.
have hWhole : pairing tau Deta = exterior_inner_form h2 hB eta starTau :=
  @current_hodge_duality_pairing R h2 n m hm tau eta.
split; first exact: esym hStar.
split; last by [].
exact: (eq_trans hStar (eq_trans hWhole (exterior_inner_symmetric h2 hB eta starTau))).
Qed.

(** Source for [current_hodge_complementary_pairing]: the same
    Hodge identity with arbitrary proofs of the complementary
    natural-degree equalities, supporting both integrals in
    Federer 4.1.33, p. 394. Only degree bookkeeping is
    transported; the multivectors and original duality are kept. *)
Theorem current_hodge_complementary_pairing (R:realType) (h2:(1+1:R)!=0)
    n m p (hm:(m<=n)%N) (hp:(p<=n)%N)
    (hMP:(n-p=m)%N) (hPM:(n-m=p)%N)
    (tau:exterior_power (R_n R n) m)
    (eta:exterior_power (R_n R n) p):
  pairing tau (form_reindex hMP (@current_duality_lower_coefficient R h2 n p hp eta))=
  exterior_inner_form h2 (@euclidean_inner_productP R n) eta
    (exterior_reindex hPM (hodge_vector h2 (@euclidean_inner_productP R n)
      (e_lambda (@coordinate_basis R n) (val (Lambda_top n))) hm tau)).
Proof.
case:p /hPM in hp hMP eta *.
have hEq:hp=leq_subr m n:=Prop_irrelevance _ _.
have hCast:hMP=subKn hm:=Prop_irrelevance _ _.
rewrite hEq hCast.
exact:current_hodge_duality_pairing.
Qed.
