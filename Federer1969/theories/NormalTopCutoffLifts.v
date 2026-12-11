(** Federer (1969), 4.5.8, pp. 481-482: the cutoff forms as test forms.
    For psi in D^{n-1}(R^n), n = d + 1, the forms theta_j = b_j p^# psi,
    omega_j = c_j p^# psi in D^{n-1}(R^{n+1}) and g_j = b_j (f_{d psi}
    o p) in D^0(R^{n+1}) have compact support in
    p^{-1}(spt psi) /\ {x : |Y_{n+1}(x)| <= 2 (j + 1)}, because
    beta_{j+1} and beta_{j+1}' vanish on {r : |r| > 2 (j + 1)} (4.1.1,
    p. 344).  Supplied proof details. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormHigherCurveDerivativeUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  CurrentCoefficientNorms CurrentDomain CurrentSpaces SmoothTestSpaces
  SmoothTestEvaluation DistributionVariationDomain CurrentZeroCovectorMaps
  SmoothCurrentFormProduct CurrentTestExteriorDerivative
  NormalTopCutoff NormalTopSlab NormalTopSlabForm NormalTopForms
  NormalTopCoefficient NormalTopIntegrable NormalTopPullbackField
  NormalTopCutoffBound NormalTopPullbackForm NormalTopCutoffDerivative
  NormalTopCutoffSupport NormalTopCutoffTests.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopCutoffLifts.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R (n + 1)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation E m := (@current_smooth_space R h2 (n + 1) setT hU m).
Local Notation ev m := (@current_smooth_value R h2 (n + 1) setT hU m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation DTX m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation dvaluesX m := (@distribution_domain_values R XT setT
  (A_m X R^o m) (DTX m) (smooth_test_values_hom (hE m))).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation dtest := (@current_test_exterior_derivative R h2 n d setT hV).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation prod k q := (@smooth_current_form_product R h2 (n + 1) k q
  setT hU).
Local Notation bf := (@normal_top_cutoff_form R h2 n).
Local Notation dirf := (@normal_top_cutoff_direction R h2 n).
Local Notation Yf := (@normal_top_height_form R h2 n).
Local Notation field := (@normal_top_pullback_field R h2 n d).
Local Notation spt := (@normal_top_pullback_support R h2 n).
Local Notation scm := (@scalar_coefficient_linear_map R R^o).
Local Notation rate := (@normal_top_cutoff_rate R h2 d).

Variable psi : DTZ d.
Local Notation Psi := (@normal_top_pullback_form R h2 d psi).
Local Notation G := (@normal_top_coefficient_form R h2 d psi).
Local Notation pt x := (exist _ x (in_setT x) : UT).

(** Source for [normal_top_cutoff_rate_coefficient]: c_j(x) =
    Y_{n+1}(x) v with v = beta_{j+1}'(Y_{n+1}(x)), Federer 4.5.8,
    p. 481.  Supporting lemma. *)
Lemma normal_top_cutoff_rate_coefficient j (x : UT) : exists v : R,
  has_norm_differential (fun t : R^o => `|t|) (fun t : R^o => `|t|)
    (fun _ => True) (normal_top_cutoff j.+1) (Y (set_val x)) (scm v) /\
  rate j x = Y (set_val x) * v.
Proof.
have [v [hv _ hd]] := @normal_top_cutoff_derivative R h2 n j (set_val x).
exists v; split=> //.
by rewrite /normal_top_cutoff_rate hd current_scalar_zero_form_inverse.
Qed.

(** Source for [normal_top_slab_cutoff_vanish]: b_j(x) = 0 when
    |Y_{n+1}(x)| > 2 (j + 1), Federer 4.5.8, p. 481 ("beta_j(r) = 0 for
    |r| >= j e", with 2 j for j e).  Supporting lemma. *)
Lemma normal_top_slab_cutoff_vanish j (x : X) :
  normal_top_slab_cutoff j.+1 x != 0 -> `|Y x| <= 2 * j.+1%:R.
Proof.
move=> hb; rewrite leNgt; apply/negP => hY; move/eqP: hb; apply.
by apply: normal_top_cutoff_outer => //; exact: ltW.
Qed.

(** Source for [normal_top_theta_exists]: theta_j = b_j p^# psi belongs
    to D^{n-1}(R^{n+1}), Federer 4.5.8, pp. 481-482.  Supplied proof
    detail. *)
Lemma normal_top_theta_exists j : exists th : DTX d,
  smooth_test_inclusion (hE d) th = prod 0 d (bf j) Psi.
Proof.
apply: (normal_top_test_lift (r := 2 * j.+1%:R)
  (@normal_top_pullback_support_compact R h2 n d psi)) => x.
have [-> _ _] := normal_top_cutoff_smooth_forms psi j (pt x).
case: (eqVneq (normal_top_slab_cutoff j.+1 x) 0) => [->|hb].
  by rewrite scale0r eqxx.
case: (pselect (normal_top_cylinder (spt psi) (pt x))) => [hc _|hc].
  by split; [exact: hc | exact: normal_top_slab_cutoff_vanish].
by rewrite normal_top_pullback_field_zero // scaler0 eqxx.
Qed.

(** Source for [normal_top_omega_exists]: omega_j = c_j p^# psi
    belongs to D^{n-1}(R^{n+1}), Federer 4.5.8, p. 481 (the form of
    "S restricted (beta_j' o Y_{n+1}) DY_{n+1}" applied to p^# psi).
    Supplied proof detail. *)
Lemma normal_top_omega_exists j : exists om : DTX d,
  smooth_test_inclusion (hE d) om = prod 0 d (prod 0 0 Yf (dirf j)) Psi.
Proof.
have [c0 [_ hc0]] := @normal_top_cutoff_differential_bound R.
apply: (normal_top_test_lift (r := 2 * j.+1%:R)
  (@normal_top_pullback_support_compact R h2 n d psi)) => x.
have [_ -> _] := normal_top_cutoff_smooth_forms psi j (pt x).
have [v [hv hr]] := normal_top_cutoff_rate_coefficient j (pt x).
have [_ _ hout] := hc0 j.+1 (Y x) v (ltn0Sn j) hv.
case: (eqVneq (rate j (pt x)) 0) => [->|hb].
  by rewrite scale0r eqxx.
case: (pselect (normal_top_cylinder (spt psi) (pt x))) => [hc _|hc].
  split; first exact: hc.
  rewrite leNgt; apply/negP => hY; move: hb; rewrite hr hout //.
  by rewrite mulr0 eqxx.
by rewrite normal_top_pullback_field_zero // scaler0 eqxx.
Qed.

(** Source for [normal_top_lower_test_exists]: g_j = b_j (f_{d psi} o p)
    belongs to D^0(R^{n+1}), Federer 4.5.8, p. 482 (the 0-form paired
    with S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}).  Supplied proof
    detail. *)
Lemma normal_top_lower_test_exists j : exists g : DTX 0,
  smooth_test_inclusion (hE 0) g = prod 0 0 (bf j) G.
Proof.
apply: (normal_top_test_lift (r := 2 * j.+1%:R)
  (@normal_top_pullback_support_compact R h2 n n (dtest psi))) => x.
have [_ _ ->] := normal_top_cutoff_smooth_forms psi j (pt x).
case: (eqVneq (normal_top_slab_cutoff j.+1 x) 0) => [->|hb].
  by rewrite scale0r eqxx.
case: (eqVneq (coef (dtest psi) (p x)) 0) => [->|hf].
  by rewrite linear0 scaler0 eqxx.
move=> _; split; last exact: normal_top_slab_cutoff_vanish.
exists (@normal_top_point R n (p x)) => //.
case: (pselect (spt (dtest psi) (@normal_top_point R n (p x)))) => // hs.
by move/eqP: hf; case; exact: normal_top_coefficient_support.
Qed.

(** Source for [normal_top_theta]: theta_j, Federer 4.5.8, p. 481.
    Definition. *)
Definition normal_top_theta j : DTX d :=
  projT1 (cid (normal_top_theta_exists j)).

(** Source for [normal_top_omega]: omega_j, Federer 4.5.8, p. 481.
    Definition. *)
Definition normal_top_omega j : DTX d :=
  projT1 (cid (normal_top_omega_exists j)).

(** Source for [normal_top_lower_test]: g_j, Federer 4.5.8, p. 482.
    Definition. *)
Definition normal_top_lower_test j : DTX 0 :=
  projT1 (cid (normal_top_lower_test_exists j)).

(** Source for [normal_top_cutoff_test_values]: theta_j(x) =
    b_j(x) (p^# psi)(x), omega_j(x) = c_j(x) (p^# psi)(x) and g_j(x) =
    b_j(x) f_{d psi}(p x), Federer 4.5.8, pp. 481-482.  Supporting
    lemma. *)
Lemma normal_top_cutoff_test_values j (x : UT) :
  [/\ dvaluesX d (normal_top_theta j) x =
      normal_top_slab_cutoff j.+1 (set_val x) *: field psi x,
    dvaluesX d (normal_top_omega j) x = rate j x *: field psi x &
    dvaluesX 0 (normal_top_lower_test j) x =
      normal_top_slab_cutoff j.+1 (set_val x) *:
        zf (coef (dtest psi) (p (set_val x)))].
Proof.
have [h1 h2' h3] := normal_top_cutoff_smooth_forms psi j x.
split.
- by rewrite -h1 -(projT2 (cid (normal_top_theta_exists j))).
- by rewrite -h2' -(projT2 (cid (normal_top_omega_exists j))).
- by rewrite -h3 -(projT2 (cid (normal_top_lower_test_exists j))).
Qed.

End NormalTopCutoffLifts.
