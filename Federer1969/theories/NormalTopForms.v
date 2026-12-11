(** Federer (1969), 4.5.8, p. 481: the forms of the statement.  The
    coordinate functions Y_1, ..., Y_{n+1} of R^{n+1} (1.1.2, 4.1.6)
    give the forms DY_1 ^ ... ^ DY_n ^ Y_{n+1} = Y_{n+1} DY_1 ^ ... ^
    DY_n in E^n(R^{n+1}), DY_{n+1} in E^1(R^{n+1}) and Y_{n+1} in
    E^0(R^{n+1}), with which S and dS are contracted in the hypotheses
    of 4.5.8.  Supporting file. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormOpenDomainLaws ContinuousMultilinearUP NormClassHigherUP
  NormRegularity NormRegularityOperations NormRegularityLinearMaps
  NormHigherCurveDerivativeUP GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness AlternatingForms ExteriorIndices
  ExteriorDeterminant CovectorProducts EuclideanCoordinateForms
  CurrentCoefficientNorms SmoothFunctionSpaceUP CurrentSpaces
  CurrentZeroCovectorMaps NormalTopCutoff NormalTopSlab NormalTopSlabForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [normal_top_lower_index_sorted]: the indices 1, ..., n
    of DY_1 ^ ... ^ DY_n in R^{n+1}, Federer 4.5.8, p. 481, increase
    (1.3.4, p. 16).  Supporting lemma. *)
Lemma normal_top_lower_index_sorted n :
  sorted ltn (map val (map_tuple (@lshift n 1) (ord_tuple n))).
Proof.
rewrite /= -map_comp (@eq_map _ _ _ val) //; exact: Lambda_top_sorted.
Qed.

Section NormalTopForms.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation E m := (@current_smooth_space R h2 (n + 1) setT hU m).
Local Notation ev m := (@current_smooth_value R h2 (n + 1) setT hU m).
Local Notation NF m := (@current_form_comass R h2 (n + 1) m).
Local Notation hNF m := (@current_form_comass_real_norm R h2 (n + 1) m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation Y := (@normal_top_height R n).

(** Source for [normal_top_lower_covector]: the constant covector
    DY_1 ^ ... ^ DY_n of R^{n+1}, Federer 4.5.8, p. 481 (products of
    the coordinate covectors DY_i, 4.1.6, p. 351, 1.4.5).
    Definition. *)
Definition normal_top_lower_covector : A_m X R^o n :=
  @omega_lambda R h2 X (n + 1) (@euclidean_coordinate_form R (n + 1)) n
    (exist (fun t : n.-tuple 'I_(n + 1) => sorted ltn (map val t)) _
      (normal_top_lower_index_sorted n)).

(** Source for [normal_top_last_covector]: the constant covector
    DY_{n+1} of R^{n+1}, Federer 4.5.8, p. 481 (4.1.6, p. 351).
    Definition. *)
Definition normal_top_last_covector : A_m X R^o 1 :=
  @euclidean_coordinate_form R (n + 1) (rshift n (ord0 : 'I_1)).

(** Source for [normal_top_height_class]: Y_{n+1} is of class infinity
    on R^{n+1}, being linear, as needed for the forms of Federer
    4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_height_class k : norm_class hNX hNA setT Y k.
Proof.
exact: (@norm_class_linear R X R^o NX NA hNX hNA setT Y k hU
  (@normal_top_height_bounded R n)).
Qed.

(** Source for [normal_top_height_form_exists]: Y_{n+1} belongs to
    E^0(R^{n+1}), the form contracted with dS in Federer 4.5.8, p. 481
    (E^0 of 4.1.7, p. 355).  Supplied proof detail. *)
Lemma normal_top_height_form_exists :
  exists g : E 0, forall x, ev 0 g x = zf (Y x).
Proof.
have hS := @current_smooth_space_laws R h2 (n + 1) setT hU 0.
have hc : norm_class_all_orders hNX (hNF 0) setT (fun x => zf (Y x)).
  move=> k; apply: (@norm_class_postcompose_linear R X R^o _ NX NA (NF 0)
    hNX hNA (hNF 0) setT Y zf k).
    exact: (@current_scalar_zero_form_bounded R h2 (n + 1)).
  exact: normal_top_height_class.
have [g hg] := smooth_function_evaluation_surjective hS hc.
by exists g => x; exact: hg.
Qed.

(** Source for [normal_top_lower_form_exists]: DY_1 ^ ... ^ DY_n ^
    Y_{n+1} = Y_{n+1} DY_1 ^ ... ^ DY_n belongs to E^n(R^{n+1}),
    Federer 4.5.8, p. 481 (E^n of 4.1.7, p. 355).  Supplied proof
    detail. *)
Lemma normal_top_lower_form_exists :
  exists g : E n, forall x, ev n g x = Y x *: normal_top_lower_covector.
Proof.
have hS := @current_smooth_space_laws R h2 (n + 1) setT hU n.
pose L := scalar_coefficient_linear_map normal_top_lower_covector.
have hL : norm_bounded_linear NA (NF n) L.
  exists (NF n normal_top_lower_covector); split.
    exact: real_seminorm_nonnegative (hNF n).1 _.
  move=> t; rewrite /L /=.
  change (NF n (t *: normal_top_lower_covector) <=
    NF n normal_top_lower_covector * `|t|).
  by rewrite (real_seminorm_scale (hNF n).1) mulrC.
have hc : norm_class_all_orders hNX (hNF n) setT (fun x => L (Y x)).
  move=> k; apply: (@norm_class_postcompose_linear R X R^o _ NX NA (NF n)
    hNX hNA (hNF n) setT Y L k hL).
  exact: normal_top_height_class.
have [g hg] := smooth_function_evaluation_surjective hS hc.
by exists g => x; exact: hg.
Qed.

(** Source for [normal_top_last_form_exists]: DY_{n+1} belongs to
    E^1(R^{n+1}), Federer 4.5.8, p. 481 (E^1 of 4.1.7, p. 355).
    Supplied proof detail (a constant form). *)
Lemma normal_top_last_form_exists :
  exists g : E 1, forall x, ev 1 g x = normal_top_last_covector.
Proof.
have hS := @current_smooth_space_laws R h2 (n + 1) setT hU 1.
have hc : norm_class_all_orders hNX (hNF 1) setT
    (fun _ => normal_top_last_covector).
  by move=> k; exact: (@norm_class_constant R X _ NX (NF 1) hNX (hNF 1)
    setT normal_top_last_covector k hU).
have [g hg] := smooth_function_evaluation_surjective hS hc.
by exists g => x; exact: hg.
Qed.

(** Source for [normal_top_height_form]: the form Y_{n+1} in
    E^0(R^{n+1}) of Federer 4.5.8, p. 481 (unique by 4.1.1, p. 343).
    Definition. *)
Definition normal_top_height_form : E 0 :=
  projT1 (cid normal_top_height_form_exists).

(** Source for [normal_top_lower_form]: the form DY_1 ^ ... ^ DY_n ^
    Y_{n+1} in E^n(R^{n+1}) of Federer 4.5.8, p. 481.  Definition. *)
Definition normal_top_lower_form : E n :=
  projT1 (cid normal_top_lower_form_exists).

(** Source for [normal_top_last_form]: the form DY_{n+1} in
    E^1(R^{n+1}) of Federer 4.5.8, p. 481.  Definition. *)
Definition normal_top_last_form : E 1 :=
  projT1 (cid normal_top_last_form_exists).

(** Source for [normal_top_height_form_value]: the values of the form
    Y_{n+1}, Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_height_form_value x :
  ev 0 normal_top_height_form x = zf (Y x).
Proof. exact: (projT2 (cid normal_top_height_form_exists)). Qed.

(** Source for [normal_top_lower_form_value]: the values of the form
    DY_1 ^ ... ^ DY_n ^ Y_{n+1}, Federer 4.5.8, p. 481.  Supporting
    lemma. *)
Lemma normal_top_lower_form_value x :
  ev n normal_top_lower_form x = Y x *: normal_top_lower_covector.
Proof. exact: (projT2 (cid normal_top_lower_form_exists)). Qed.

(** Source for [normal_top_last_form_value]: the values of the form
    DY_{n+1}, Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_last_form_value x :
  ev 1 normal_top_last_form x = normal_top_last_covector.
Proof. exact: (projT2 (cid normal_top_last_form_exists)). Qed.

End NormalTopForms.
