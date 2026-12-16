(** OpenAI (2026), §2, blueprint lt:new-projection-field.
    Regularity of the tangent projector in a straightening chart.
    Adapted from AllardFiniteTangentProjectorClass.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates GrassmannHomogeneousSpace GrassmannSubspaces ModuleQuotient SubspaceCarrier EuclideanHomOperator EuclideanHomInnerCharts NormRegularity
  NormRegularityOperations NormDifferentialUP NormDifferentialDirectional
  NormDiffeomorphismUP NormDifferentialChain NormDifferentialInverseIdentities
  EuclideanSubmanifoldUP SubmanifoldTangentPlane SubmanifoldStraighteningTangent TangentConeUP RelativeClassUP.
From Allard Require Import AllardHomInnerProduct AllardProjectionFormula AllardProjectionSmooth FiniteSubmanifoldDerivative.
From Allard Require Import AllardFiniteTangentProjector.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TangentRegularity.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation Q := (@euclidean_inner_product R m).
Local Notation hQ := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation GH := (inner_norm_real_norm (@euclidean_hom_inner_productP R n n)).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation Tan M x := (norm_tangent_cone N M x).
Local Notation e := (@coordinate_basis R n).
Local Notation he := (@coordinate_basisP R n).
Local Notation one := (hom_of_linear (linear_id X)).

(** Source for [aer_tangent_projector_class]: blueprint
    lt:new-projection-field, item:lt:pf:class, eq:lt:pf:chart.
    As in Allard (1972), 2.5(1), the differential of the inverse
    chart maps the coordinate plane to the tangent plane. Retain
    all the derivatives supplied by Federer (1969), 3.1.11, p. 220. *)
Theorem aer_tangent_projector_class (j : nat) (M : set X) :
  @is_euclidean_submanifold R n m j.+2 M -> @norm_class_relative R X H N ON GN GO M M (tau M) j.+1.
Proof.
move=> hM x hx.
have [U [V [s [t [Z hSt]]]]]:=hM x hx.
have hDf := submanifold_straightening_diffeomorphism hSt.
have hxU := norm_domain_interior_member GN (submanifold_straightening_neighbourhood hSt).
have [Ds [hDsC hDs]] := @finite_euclidean_raw_differential R n n j.+1 U s
  (norm_diffeomorphism_forward_class hDf).
have [Dt [hDtC hDt]] := @finite_euclidean_raw_differential R n n j.+1 V t
  (norm_diffeomorphism_inverse_class hDf).
have hsV y (hy:U y) : V (s y) := norm_diffeomorphism_maps hDf hy.
have htU y (hy:V y) : U (t y) := norm_diffeomorphism_inverse_maps hDf hy.
have hts y (hy:U y) : t (s y)=y := norm_diffeomorphism_left_inverse hDf hy.
have hst y (hy:V y) : s (t y)=y := norm_diffeomorphism_right_inverse hDf hy.
have hLeft y (hy:U y) : cancel (Ds y) (Dt (s y)).
  have h := @norm_differentials_left_inverse R X X N N GN GN U V s t y (Ds y) (Dt (s y))
    hsV hts (hDs _ hy) (hDt _ (hsV _ hy)).
  move=> w; exact (congr1 (fun F:H=>F w) h).
have hRight y (hy:U y) : cancel (Dt (s y)) (Ds y).
  have hs := hDs _ hy.
  have hS : has_norm_differential N N U s (t (s y)) (Ds y) by rewrite hts.
  have h := @norm_differentials_left_inverse R X X N N GN GN V U t s (s y) (Dt (s y)) (Ds y)
    htU hst (hDt _ (hsV _ hy)) hS.
  move=> w; exact (congr1 (fun F:H=>F w) h).
pose L y := if pselect (U y) is left _ then Dt (s y) else one.
have hLE y (hy:U y) : L y=Dt (s y) by rewrite /L; case: pselect.
have hLi y : injective (L y).
  rewrite /L; case: pselect=> [hy|_]; last by move=> u v.
  exact: can_inj (hRight y hy).
pose S := @grassmann_projection R Y X Q P hQ hP m (@coordinate_basis R m) (@coordinate_basisP R m) Z.
have [hSZ hSperp] := @grassmann_projectionP R Y X Q P hQ hP m (@coordinate_basis R m) (@coordinate_basisP R m) Z.
have hSfix w (hw : grassmann_val Z w) : S w=w.
  exact (@grassmann_projection_fixed R Y X Q P hQ hP m (@coordinate_basis R m) (@coordinate_basisP R m) Z w hw).
have hSidem w : S (S w)=S w := hSfix _ (hSZ w).
have hSsym v w : P (S v) w = P v (S w).
  have /eqP hv := @hSperp v (S w) (hSZ w).
  have /eqP hw := @hSperp w (S v) (hSZ v).
  move: hv hw; rewrite !(bilBl (inner_bilinear hP)) !subr_eq0=> /eqP hv /eqP hw.
  by rewrite (inner_symmetric hP (S v) w) hw (inner_symmetric hP (S w) (S v)) hv.
have hI y : injective (projection_formula_operator (L y) S).
  apply: (projection_formula_operator_injective (L y) hSidem hSsym).2.
  by move=> v _ hv; apply: (hLi y); rewrite hv (lin0 (hom_linear (L y))).
have hLC : norm_class GN GO U L j.+1.
  have hsC := norm_class_lower (leqnSn j.+1) (norm_diffeomorphism_forward_class hDf).
  have hComp := @norm_class_compose_on R X X H N N ON GN GN GO U V s Dt j.+1 hsV hsC hDtC.
  exact: (norm_class_domain_agreement (fun y hy=>esym (hLE y hy)) hComp).
have hLh := (@euclidean_operator_inner_norm_class R X N GN n e he n n U L j.+1).1 hLC.
have hSh : norm_class GN GH U (fun _=>S) j.+1.
  exact (@norm_class_constant R X H N _ GN GH U S j.+1
    (fun y hy=>(@norm_class_continuous R X H N ON GN GO U L j.+1 hLC y hy).1)).
pose F := @allard_projection_formula_map R n n X L (fun _=>S) hI.
have hFh : norm_class GN GH U F j.+1 :=
  @projection_formula_norm_class R X N GN n e he n n j.+1 U L (fun _=>S) hI hLh hSh.
have hFC := (@euclidean_operator_inner_norm_class R X N GN n e he n n U F j.+1).2 hFh.
exists U,F; split=> //; split=> // y hy hyU; split=> //.
have [W hW] := @submanifold_tangent_plane R n m j.+2 M y isT hM hy.
have hTan v := @submanifold_straightening_tangent R n m j.+2 M U V x s t Z Ds
  isT hSt hDs y hyU hy v.
have hImage v : (exists w, F y w=v) <-> Tan M y v.
  rewrite hTan /F (@projection_formula_map_image R n n (L y) S (hI y) hSidem).
  split.
  - by move=> [w <-]; rewrite hLE // (hRight y hyU); exact: hSZ.
  - move=> hv; exists (Ds y v).
    by rewrite hSfix // hLE // (hLeft y hyU).
have hProj : @allard_is_finite_tangent_projector R n m M y (F y).
  split=> //; exists W; split=> //; split.
  - move=> v; rewrite -hW; apply/(hImage _); by exists v.
  - move=> v w hw.
    have [u <-] : exists u, F y u=w by apply/(hImage _); rewrite hW.
    have hIdem := @projection_formula_map_idempotent R n n (L y) S (hI y) hSidem u.
    change (F y (F y u)=F y u) in hIdem.
    have he := @projection_formula_map_symmetric R n n (L y) S (hI y) hSidem hSsym v (F y u).
    change (P (F y v) (F y u) = P v (F y (F y u))) in he.
    by rewrite (bilBl (inner_bilinear hP)) he hIdem subrr.
exact: (@allard_finite_tangent_projector_unique R n m M y _ _
  (@allard_finite_tangent_projector_specification R n m M j.+2 y isT hM hy) hProj).
Qed.
End TangentRegularity.
