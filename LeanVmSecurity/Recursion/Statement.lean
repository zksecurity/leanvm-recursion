/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Compiled.Indexed

/-! Aggregation statements from leanMultisig §10.1.1. The bytecode table has its instruction
variables first and its four tuple-slot variables last. Digests are bindings, not injective maps. -/

set_option autoImplicit false

@[expose] public section
namespace LeanVmSecurity.Recursion

open LeanVmSecurity.Field LeanVmSecurity.Semantics LeanVmSecurity.Protocol
open Interaction Interaction.Oracle Interaction.Oracle.Security


/-- Global aggregation data; every proof supplies its own announced production layout. -/
structure Setup where
  /-- The aggregation guest's semantic program. -/
  program : Program
  /-- The fixed production Johnson profile. -/
  choices : Instance.JohnsonChoices
  /-- Semantic well-formedness needed to recover an execution from stack constraints. -/
  wellFormed : Arithmetization.WellFormedBytecode program

/-- The production configuration of one checked announcement, independent of other nodes. -/
structure NodeSetup extends Setup where
  /-- The node's announced memory, row counts and PCS rate, with their cap certificate. -/
  announcement : Compiled.CheckedAnnouncement program

/-- Node configurations coerce to the global program and production profile. -/
instance : Coe NodeSetup Setup := ⟨NodeSetup.toSetup⟩

/-- Physical stack log-size derived from this node's announcement. -/
abbrev NodeSetup.stackLog (setup : NodeSetup) := Instance.stackVars setup.program setup.announcement.val.layout

/-- Keccak pack log-size derived from this node's announcement. -/
abbrev NodeSetup.packs (setup : NodeSetup) := Instance.packs setup.announcement.val.layout

/-- The node's concrete parameters at its VM public input. -/
def NodeSetup.params (setup : NodeSetup) (input : PublicInput) :=
  setup.announcement.params setup.choices input

/-- The protocol shape of this node, with a phantom zero public input. -/
def NodeSetup.base (setup : NodeSetup) := setup.params ⟨fun _ => 0⟩

/-- Specialize the global program and profile to one checked announcement. -/
def Setup.node (setup : Setup) (announcement : Compiled.CheckedAnnouncement setup.program) : NodeSetup :=
  ⟨setup, announcement⟩

/-- The number of variables of the one fixed bytecode multilinear. -/
abbrev Setup.variables (setup : Setup) : ℕ := setup.program.logSize + 4

/-- Bytecode entries in slot-major order; only slots 3 through 13 are populated. -/
def Setup.bytecodeTable (setup : Setup) (index : ℕ) : K :=
  (Arithmetization.encodeSlots (setup.program.code
    ⟨index % 2 ^ setup.program.logSize, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)).get
      ⟨index / 2 ^ setup.program.logSize % 16, Nat.mod_lt _ (by decide)⟩

/-- Serialized public bytecode; the transcript IV binds the same table as the deferred claim. -/
def Setup.bytecode (setup : Setup) : ByteArray :=
  Commit.leafBytes (List.ofFn fun i : Fin (2 ^ setup.variables) => setup.bytecodeTable i.val)

/-- The deferred table's serialized words are exactly the canonical program seed. -/
theorem Setup.bytecode_eq_programBytes (setup : Setup) :
    setup.bytecode = Commit.programBytes setup.program := by
  unfold Setup.bytecode Commit.programBytes
  apply congrArg Commit.leafBytes
  have size : 2 ^ setup.variables = 16 * 2 ^ setup.program.logSize := by
    change 2 ^ (setup.program.logSize + 4) = _
    rw [pow_add]
    exact Nat.mul_comm _ _
  apply List.ext_getElem
  · simpa only [List.length_ofFn, Commit.programWords_length] using size
  · intro i leftBound rightBound
    have bounded : i < 16 * 2 ^ setup.program.logSize := by
      simpa only [List.length_ofFn, size] using leftBound
    have quotient : i / 2 ^ setup.program.logSize < 16 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr bounded
    let slot : Fin 16 := ⟨i / 2 ^ setup.program.logSize, quotient⟩
    let row : Fin (2 ^ setup.program.logSize) :=
      ⟨i % 2 ^ setup.program.logSize, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    have word := Commit.programWords_getD setup.program slot row
    have index : slot.val * 2 ^ setup.program.logSize + row.val = i := by
      exact Nat.div_add_mod' i (2 ^ setup.program.logSize)
    rw [index] at word
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem rightBound,
      Option.getD_some] at word
    simp only [List.getElem_ofFn, Setup.bytecodeTable, Nat.mod_eq_of_lt quotient]
    exact word.symm

/-- Evaluation of the fixed public bytecode multilinear at an exact-width point. -/
def Setup.bytecodeMle (setup : Setup) (point : Fin setup.variables → E) : E :=
  mle setup.variables (fun i => ofK (setup.bytecodeTable i)) (List.ofFn point)

/-- One deferred bytecode evaluation, with no implicit padding coordinates. -/
structure Claim (setup : Setup) where
  /-- The low instruction coordinates followed by four slot coordinates. -/
  point : Fin setup.variables → E
  /-- The claimed bytecode value. -/
  value : E
  deriving DecidableEq

/-- Native truth of a deferred bytecode claim. -/
def Claim.True {setup : Setup} (claim : Claim setup) : Prop :=
  setup.bytecodeMle claim.point = claim.value

/-- Native claim truth is decided by fixed-public-bytecode evaluation and field equality. -/
instance {setup : Setup} (claim : Claim setup) : Decidable claim.True :=
  inferInstanceAs (Decidable (setup.bytecodeMle claim.point = claim.value))

/-- Point coordinates followed by the value, each encoded as a full 192-bit scalar. -/
def Claim.words {setup : Setup} (claim : Claim setup) : List E :=
  List.ofFn claim.point ++ [claim.value]


/-- One signature assertion; the XMSS leaf index is part of its raw signature, not its claim. -/
structure SignatureClaim where
  /-- The 32-byte public key. -/
  publicKey : Commit.Digest
  /-- The 32-byte signed message. -/
  message : Commit.Digest
  deriving DecidableEq

/-- The fixed 64-byte public-key/message encoding. -/
def SignatureClaim.bytes (claim : SignatureClaim) : List UInt8 :=
  claim.publicKey.toList ++ claim.message.toList

/-- Big-endian ordering key for fixed-width signature claims. -/
def SignatureClaim.orderKey (claim : SignatureClaim) : ℕ :=
  claim.bytes.foldl (fun value byte => 256 * value + byte.toNat) 0

/-- The claim-list preimage in the given order, with exactly 64 bytes per occurrence and no
length prefix. -/
def claimListBytes (claims : List SignatureClaim) : ByteArray :=
  ⟨(claims.flatMap SignatureClaim.bytes).toArray⟩

/-- Keccak-256 of the fixed-width claim list in the given order. -/
def claimListDigest (claims : List SignatureClaim) : Commit.Digest :=
  Commit.hash (claimListBytes claims)


/-- Optional DA statement whose digest may be passed through from a child. -/
structure DaClaim where
  /-- The encoded blob matrix's root. -/
  root : Commit.Digest
  /-- The external membership-test challenge. -/
  challenge : E

/-- A recursive publication may expose only its digest; the native root supplies its preimage. -/
inductive DaPublication where
  /-- The absent DA arm has the all-zero digest. -/
  | none
  /-- A direct or externally supplied DA root and membership challenge. -/
  | some (claim : DaClaim)
  /-- An inherited child publication exposes no root preimage in the guest memory. -/
  | digest (value : Commit.Digest)

/-- Native DA binding: root and three challenge limbs followed by one zero limb. -/
def daDigest : DaPublication → Commit.Digest
  | .none => Vector.replicate 32 0
  | .digest value => value
  | .some claim => Commit.hash (⟨claim.root.toArray⟩ ++
      Commit.leafBytes [claim.challenge.limb 0, claim.challenge.limb 1,
        claim.challenge.limb 2, 0])

/-- The statement a guest execution publishes, as it holds it in memory. -/
structure PublishedStatement (setup : Setup) where
  /-- The program IV, supplied to the guest as advice. -/
  iv : Commit.Digest
  /-- Published leanXMSS assertions, in memory order. -/
  xmss : List SignatureClaim
  /-- Published leanSPHINCS assertions, in memory order. -/
  sphincs : List SignatureClaim
  /-- The selected DA digest. -/
  da : Commit.Digest
  /-- The claim discharged by the parent, or natively at the root. -/
  carried : Claim setup
  deriving DecidableEq

/-- A node's setup announcement, published claims and carried evaluation claim. -/
structure Statement (setup : Setup) where
  /-- The eight setup integers absorbed before this node's commitment. -/
  announcement : Compiled.Announcement
  /-- The program IV; only the root verifier pins it to the deployment's. -/
  iv : Commit.Digest
  /-- Published leanXMSS assertions. -/
  xmss : List SignatureClaim
  /-- Published leanSPHINCS assertions. -/
  sphincs : List SignatureClaim
  /-- At most one DA claim. -/
  da : DaPublication
  /-- The claim discharged by the parent, or natively at the root. -/
  carried : Claim setup

/-- The hashed part of a statement, with the DA publication reduced to its digest. -/
def Statement.published {setup : Setup} (statement : Statement setup) : PublishedStatement setup :=
  ⟨statement.iv, statement.xmss, statement.sphincs, daDigest statement.da, statement.carried⟩

/-- Rust pairs the deferred point and value cells, appending one zero scalar at odd length. -/
def Claim.paddedWords {setup : Setup} (claim : Claim setup) : List E :=
  claim.words ++ if claim.words.length % 2 = 1 then [0] else []

/-- Production public-input preimage: four digests followed by the paired deferred scalars. -/
def PublishedStatement.preimage {setup : Setup} (statement : PublishedStatement setup) : ByteArray :=
  ⟨statement.iv.toArray ++
    (claimListDigest statement.xmss).toArray ++ (claimListDigest statement.sphincs).toArray ++
    statement.da.toArray⟩ ++
      Commit.leafBytes (Commit.extensionLeaf statement.carried.paddedWords)

/-- Keccak of the statement preimage. -/
def PublishedStatement.digest {setup : Setup} (statement : PublishedStatement setup) : Commit.Digest :=
  Commit.hash statement.preimage

/-- Decode an already computed digest, sharing its bytes across every public-word lookup. -/
@[noinline, nospecialize] def digestInput (digest : Commit.Digest) : PublicInput :=
  ⟨fun i => wordLane (Commit.readWord ⟨digest.toArray⟩ (8 * i.val))⟩

/-- The digest as the VM's four little-endian public-input words. -/
def PublishedStatement.publicInput {setup : Setup} (statement : PublishedStatement setup) :
    PublicInput :=
  digestInput statement.digest

/-- The VM public input is Keccak of the ordered aggregation claim payload. -/
def Statement.digest {setup : Setup} (statement : Statement setup) : Commit.Digest :=
  statement.published.digest

/-- The statement's digest as the VM's four public-input words. -/
def Statement.publicInput {setup : Setup} (statement : Statement setup) : PublicInput :=
  statement.published.publicInput

/-- The compiled statement pairs the separately absorbed setup with the aggregation public input. -/
def Statement.compiled {setup : Setup} (statement : Statement setup) : Compiled.Statement :=
  ⟨statement.announcement, statement.publicInput⟩

/-- The production preimage pads its `kbc + 5` deferred scalars to an even count. -/
theorem PublishedStatement.preimage_size {setup : Setup} (statement : PublishedStatement setup) :
    statement.preimage.size = 128 +
      (setup.program.logSize + 5 + if (setup.program.logSize + 5) % 2 = 1 then 1 else 0) * 24 := by
  have limbs (words : List E) : (Commit.extensionLeaf words).length = words.length * 3 := by
    induction words with
    | nil => rfl
    | cons word words ih => simp only [Commit.extensionLeaf, List.flatMap_cons,
        List.length_append, List.length_cons, List.length_nil] at *; omega
  have bytes (words : List K) : (Commit.leafBytes words).size = words.length * 8 := by
    change (words.flatMap Commit.wordBytes).length = _
    induction words with
    | nil => rfl
    | cons word words ih => simp only [List.flatMap_cons, List.length_append,
        Commit.wordBytes_length, List.length_cons] at *; omega
  have pointLength : (List.ofFn statement.carried.point).length = setup.program.logSize + 4 :=
    List.length_ofFn
  unfold PublishedStatement.preimage
  rw [ByteArray.size_append, bytes, limbs]
  simp only [ByteArray.size, Array.size_append, Vector.size_toArray, Claim.paddedWords, Claim.words,
    List.length_append, List.length_cons, List.length_nil]
  rw [pointLength]
  split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- Every four-word VM input reconstructed from a digest recovers that exact digest. -/
theorem digestInput_digest (digest : Commit.Digest) :
    Compiled.publicInputDigest (digestInput digest) = digest := by
  apply Vector.ext
  intro i hi
  simp only [Compiled.publicInputDigest, digestInput, Vector.getElem_ofFn,
    Commit.wordBytes, laneWord_wordLane, List.getElem?_map,
    List.getElem?_range (Nat.mod_lt i (by decide : 0 < 8)), Option.map_some,
    Option.getD_some]
  rw [Commit.readWord_byte _ _ ⟨i % 8, Nat.mod_lt _ (by decide)⟩]
  have address : 8 * (i / 8) + i % 8 = i := by omega
  rw [address, getElem!_pos _ i (by simpa only [ByteArray.size, Vector.size_toArray] using hi)]
  rfl

/-- The four-limb public input round-trips to the statement's digest. -/
theorem PublishedStatement.publicInput_digest {setup : Setup} (statement : PublishedStatement setup) :
    Compiled.publicInputDigest statement.publicInput = statement.digest :=
  digestInput_digest statement.digest

end LeanVmSecurity.Recursion
