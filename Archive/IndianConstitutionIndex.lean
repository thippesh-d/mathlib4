/-
Copyright (c) 2026 The Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

/-!
Complete structural index of the Constitution of India (text as on 10 September 2026).

Generated from the official PDF's table of contents: every Part, every Article (including
lettered articles such as 21A and the omitted ones), the twelve Schedules and the Preamble.
The theorems at the end are checked by the Lean kernel (`decide +kernel`) and validate the
extracted data (completeness of numbering 1–395, ordering, uniqueness, Part III = Arts. 12–35, …).

This file records *structure and headings*, not the full operative wording of each article.
The semantic model of selected provisions is in `Archive/IndianConstitution.lean`.
-/

@[expose] public section

namespace IndianConstitutionIndex

/-- The Parts of the Constitution (Part VII is omitted but still listed). -/
inductive Part
  | PI
  | PII
  | PIII
  | PIV
  | PIVA
  | PV
  | PVI
  | PVII
  | PVIII
  | PIX
  | PIXA
  | PIXB
  | PX
  | PXI
  | PXII
  | PXIII
  | PXIV
  | PXIVA
  | PXV
  | PXVI
  | PXVII
  | PXVIII
  | PXIX
  | PXX
  | PXXI
  | PXXII
  deriving DecidableEq, Repr

def Part.roman : Part → String
  | .PI => "I"
  | .PII => "II"
  | .PIII => "III"
  | .PIV => "IV"
  | .PIVA => "IVA"
  | .PV => "V"
  | .PVI => "VI"
  | .PVII => "VII"
  | .PVIII => "VIII"
  | .PIX => "IX"
  | .PIXA => "IXA"
  | .PIXB => "IXB"
  | .PX => "X"
  | .PXI => "XI"
  | .PXII => "XII"
  | .PXIII => "XIII"
  | .PXIV => "XIV"
  | .PXIVA => "XIVA"
  | .PXV => "XV"
  | .PXVI => "XVI"
  | .PXVII => "XVII"
  | .PXVIII => "XVIII"
  | .PXIX => "XIX"
  | .PXX => "XX"
  | .PXXI => "XXI"
  | .PXXII => "XXII"

def Part.title : Part → String
  | .PI => "The Union And Its Territory"
  | .PII => "Citizenship"
  | .PIII => "Fundamental Rights"
  | .PIV => "Directive Principles Of State Policy"
  | .PIVA => "Fundamental Duties"
  | .PV => "The Union"
  | .PVI => "The States"
  | .PVII => "The States In Part B Of The First Schedule"
  | .PVIII => "The Union Territories"
  | .PIX => "The Panchayats"
  | .PIXA => "The Municipalities"
  | .PIXB => "The Co-Operative Societies"
  | .PX => "The Scheduled And Tribal Areas"
  | .PXI => "Relations Between The Union And The States"
  | .PXII => "Finance, Property, Contracts And Suits"
  | .PXIII => "Trade, Commerce And Intercourse Within The Territory Of India"
  | .PXIV => "Services Under The Union And The States"
  | .PXIVA => "Tribunals"
  | .PXV => "Elections"
  | .PXVI => "Special Provisions Relating To Certain Classes"
  | .PXVII => "Official Language"
  | .PXVIII => "Emergency Provisions"
  | .PXIX => "Miscellaneous"
  | .PXX => "Amendment Of The Constitution"
  | .PXXI => "Temporary, Transitional And Special Provisions"
  | .PXXII => "Short Title, Commencement, Authoritative Text In Hindi And Repeals"

/-- All Parts, in order. -/
def Part.all : List Part := [
    .PI, .PII, .PIII, .PIV, .PIVA, .PV, .PVI, .PVII, .PVIII, .PIX, .PIXA, .PIXB, .PX, .PXI, .PXII,
    .PXIII, .PXIV, .PXIVA, .PXV, .PXVI, .PXVII, .PXVIII, .PXIX, .PXX, .PXXI, .PXXII]

/-- A table-of-contents entry for one article. `suffix` is the letter part (`"A"` in `21A`). -/
structure Entry where
  num : Nat
  suffix : String
  title : String
  part : Part
  omitted : Bool
  deriving Repr

/-- All articles of the Constitution, in order. -/
def entries : List Entry := [
  ⟨1, "", "Name and territory of the Union", .PI, false⟩,
  ⟨2, "", "Admission or establishment of new States", .PI, false⟩,
  ⟨2, "A", "Sikkim to be associated with the Union", .PI, true⟩,
  ⟨3, "", "Formation of new States and alteration of areas, boundaries or names of existing States",
    .PI, false⟩,
  ⟨4, "", "Laws made under articles 2 and 3 to provide for the amendment of the First and the \
      Fourth Schedules and supplemental, incidental and consequential matters", .PI, false⟩,
  ⟨5, "", "Citizenship at the commencement of the Constitution", .PII, false⟩,
  ⟨6, "", "Rights of citizenship of certain persons who have migrated to India from Pakistan",
    .PII, false⟩,
  ⟨7, "", "Rights of citizenship of certain migrants to Pakistan", .PII, false⟩,
  ⟨8, "", "Rights of citizenship of certain persons of Indian origin residing outside India",
    .PII, false⟩,
  ⟨9, "", "Persons voluntarily acquiring citizenship of a foreign State not to be citizens",
    .PII, false⟩,
  ⟨10, "", "Continuance of the rights of citizenship", .PII, false⟩,
  ⟨11, "", "Parliament to regulate the right of citizenship by law", .PII, false⟩,
  ⟨12, "", "Definition", .PIII, false⟩,
  ⟨13, "", "Laws inconsistent with or in derogation of the fundamental rights. Right to Equality",
    .PIII, false⟩,
  ⟨14, "", "Equality before law", .PIII, false⟩,
  ⟨15, "", "Prohibition of discrimination on grounds of religion, race, caste, sex or place of \
      birth", .PIII, false⟩,
  ⟨16, "", "Equality of opportunity in matters of public employment", .PIII, false⟩,
  ⟨17, "", "Abolition of Untouchability", .PIII, false⟩,
  ⟨18, "", "Abolition of titles. Right to Freedom", .PIII, false⟩,
  ⟨19, "", "Protection of certain rights regarding freedom of speech, etc", .PIII, false⟩,
  ⟨20, "", "Protection in respect of conviction for offences", .PIII, false⟩,
  ⟨21, "", "Protection of life and personal liberty", .PIII, false⟩,
  ⟨21, "A", "Right to education", .PIII, false⟩,
  ⟨22, "", "Protection against arrest and detention in certain cases. Right against Exploitation",
    .PIII, false⟩,
  ⟨23, "", "Prohibition of traffic in human beings and forced labour", .PIII, false⟩,
  ⟨24, "", "Prohibition of employment of children in factories, etc. Right to Freedom of Religion",
    .PIII, false⟩,
  ⟨25, "", "Freedom of conscience and free profession, practice and propagation of religion",
    .PIII, false⟩,
  ⟨26, "", "Freedom to manage religious affairs", .PIII, false⟩,
  ⟨27, "", "Freedom as to payment of taxes for promotion of any particular religion", .PIII, false⟩,
  ⟨28, "", "Freedom as to attendance at religious instruction or religious worship in certain \
      educational institutions. Cultural and Educational Rights", .PIII, false⟩,
  ⟨29, "", "Protection of interests of minorities", .PIII, false⟩,
  ⟨30, "", "Right of minorities to establish and administer educational institutions",
    .PIII, false⟩,
  ⟨31, "", "Compulsory acquisition of property —Omitted.] Saving of Certain Laws", .PIII, true⟩,
  ⟨31, "A", "Saving of Laws providing for acquisition of estates, etc", .PIII, false⟩,
  ⟨31, "B", "Validation of certain Acts and Regulations", .PIII, false⟩,
  ⟨31, "C", "Saving of laws giving effect to certain directive principles", .PIII, false⟩,
  ⟨31, "D", "Saving of laws in respect of anti-national activities.—Omitted.] Right to \
      Constitutional Remedies", .PIII, true⟩,
  ⟨32, "", "Remedies for enforcement of rights conferred by this Part", .PIII, false⟩,
  ⟨32, "A", "Constitutional validity of State laws not to be considered in proceedings under \
      article 32", .PIII, true⟩,
  ⟨33, "", "Power of Parliament to modify the rights conferred by this Part in their application \
      to Forces, etc", .PIII, false⟩,
  ⟨34, "", "Restriction on rights conferred by this Part while martial law is in force in any area",
    .PIII, false⟩,
  ⟨35, "", "Legislation to give effect to the provisions of this Part", .PIII, false⟩,
  ⟨36, "", "Definition", .PIV, false⟩,
  ⟨37, "", "Application of the principles contained in this Part", .PIV, false⟩,
  ⟨38, "", "State to secure a social order for the promotion of welfare of the people",
    .PIV, false⟩,
  ⟨39, "", "Certain principles of policy to be followed by the State", .PIV, false⟩,
  ⟨39, "A", "Equal justice and free legal aid", .PIV, false⟩,
  ⟨40, "", "Organisation of village panchayats", .PIV, false⟩,
  ⟨41, "", "Right to work, to education and to public assistance in certain cases", .PIV, false⟩,
  ⟨42, "", "Provision for just and humane conditions of work and maternity relief", .PIV, false⟩,
  ⟨43, "", "Living wage, etc., for workers", .PIV, false⟩,
  ⟨43, "A", "Participation of workers in management of Industries", .PIV, false⟩,
  ⟨43, "B", "Promotion of co-operative societies", .PIV, false⟩,
  ⟨44, "", "Uniform civil code for the citizens", .PIV, false⟩,
  ⟨45, "", "Provision for early childhood care and education to children below the age of six \
      years",
    .PIV, false⟩,
  ⟨46, "", "Promotion of educational and economic interests of Scheduled Castes, Scheduled Tribes \
      and other weaker sections", .PIV, false⟩,
  ⟨47, "", "Duty of the State to raise the level of nutrition and the standard of living and to \
      improve public health", .PIV, false⟩,
  ⟨48, "", "Organisation of agriculture and animal husbandry", .PIV, false⟩,
  ⟨48, "A", "Protection and improvement of environment and safeguarding of forests and wild life",
    .PIV, false⟩,
  ⟨49, "", "Protection of monuments and places and objects of national importance", .PIV, false⟩,
  ⟨50, "", "Separation of judiciary from executive", .PIV, false⟩,
  ⟨51, "", "Promotion of international peace and security", .PIV, false⟩,
  ⟨51, "A", "Fundamental duties", .PIVA, false⟩,
  ⟨52, "", "The President of India", .PV, false⟩,
  ⟨53, "", "Executive power of the Union", .PV, false⟩,
  ⟨54, "", "Election of President", .PV, false⟩,
  ⟨55, "", "Manner of election of President", .PV, false⟩,
  ⟨56, "", "Term of office of President", .PV, false⟩,
  ⟨57, "", "Eligibility for re-election", .PV, false⟩,
  ⟨58, "", "Qualifications for election as President", .PV, false⟩,
  ⟨59, "", "Conditions of President’s office", .PV, false⟩,
  ⟨60, "", "Oath or affirmation by the President", .PV, false⟩,
  ⟨61, "", "Procedure for impeachment of the President", .PV, false⟩,
  ⟨62, "", "Time of holding election to fill vacancy in the office of President and the term of \
      office of person elected to fill casual vacancy", .PV, false⟩,
  ⟨63, "", "The Vice-President of India", .PV, false⟩,
  ⟨64, "", "The Vice-President to be ex officio Chairman of the Council of States", .PV, false⟩,
  ⟨65, "", "The Vice-President to act as President or to discharge his functions during casual \
      vacancies in the office, or during the absence, of President", .PV, false⟩,
  ⟨66, "", "Election of Vice-President", .PV, false⟩,
  ⟨67, "", "Term of office of Vice-President", .PV, false⟩,
  ⟨68, "", "Time of holding election to fill vacancy in the office of Vice-President and the term \
      of office of person elected to fill casual vacancy", .PV, false⟩,
  ⟨69, "", "Oath or affirmation by the Vice-President", .PV, false⟩,
  ⟨70, "", "Discharge of President’s functions in other contingencies", .PV, false⟩,
  ⟨71, "", "Matters relating to, or connected with, the election of a President or Vice-President",
    .PV, false⟩,
  ⟨72, "", "Power of President to grant pardons, etc., and to suspend, remit or commute sentences \
      in certain cases", .PV, false⟩,
  ⟨73, "", "Extent of executive power of the Union. Council of Ministers", .PV, false⟩,
  ⟨74, "", "Council of Ministers to aid and advise President", .PV, false⟩,
  ⟨75, "", "Other provisions as to Ministers. The Attorney-General for India", .PV, false⟩,
  ⟨76, "", "Attorney-General for India. Conduct of Government Business", .PV, false⟩,
  ⟨77, "", "Conduct of business of the Government of India", .PV, false⟩,
  ⟨78, "", "Duties of Prime Minister as respects the furnishing of information to the President, \
      etc", .PV, false⟩,
  ⟨79, "", "Constitution of Parliament", .PV, false⟩,
  ⟨80, "", "Composition of the Council of States", .PV, false⟩,
  ⟨81, "", "Composition of the House of the People", .PV, false⟩,
  ⟨82, "", "Readjustment after each census", .PV, false⟩,
  ⟨83, "", "Duration of Houses of Parliament", .PV, false⟩,
  ⟨84, "", "Qualification for membership of Parliament", .PV, false⟩,
  ⟨85, "", "Sessions of Parliament, prorogation and dissolution", .PV, false⟩,
  ⟨86, "", "Right of President to address and send messages to Houses", .PV, false⟩,
  ⟨87, "", "Special address by the President", .PV, false⟩,
  ⟨88, "", "Rights of Ministers and Attorney-General as respects Houses. Officers of Parliament",
    .PV, false⟩,
  ⟨89, "", "The Chairman and Deputy Chairman of the Council of States", .PV, false⟩,
  ⟨90, "", "Vacation and resignation of, and removal from, the office of Deputy Chairman",
    .PV, false⟩,
  ⟨91, "", "Power of the Deputy Chairman or other person to perform the duties of the office of, \
      or to act as, Chairman", .PV, false⟩,
  ⟨92, "", "The Chairman or the Deputy Chairman not to preside while a resolution for his removal \
      from office is under consideration", .PV, false⟩,
  ⟨93, "", "The Speaker and Deputy Speaker of the House of the People", .PV, false⟩,
  ⟨94, "", "Vacation and resignation of, and removal from, the offices of Speaker and Deputy \
      Speaker", .PV, false⟩,
  ⟨95, "", "Power of the Deputy Speaker or other person to perform the duties of the office of, or \
      to act as, Speaker", .PV, false⟩,
  ⟨96, "", "The Speaker or the Deputy Speaker not to preside while a resolution for his removal \
      from office is under consideration", .PV, false⟩,
  ⟨97, "", "Salaries and allowances of the Chairman and Deputy Chairman and the Speaker and Deputy \
      Speaker", .PV, false⟩,
  ⟨98, "", "Secretariat of Parliament. Conduct of Business", .PV, false⟩,
  ⟨99, "", "Oath or affirmation by members", .PV, false⟩,
  ⟨100, "", "Voting in Houses, power of Houses to act notwithstanding vacancies and quorum. \
      Disqualifications of Members", .PV, false⟩,
  ⟨101, "", "Vacation of seats", .PV, false⟩,
  ⟨102, "", "Disqualifications for membership", .PV, false⟩,
  ⟨103, "", "Decision on questions as to disqualifications of members", .PV, false⟩,
  ⟨104, "", "Penalty for sitting and voting before making oath or affirmation under article 99 or \
      when not qualified or when disqualified. Powers, Privileges and Immunities of Parliament and \
      its Members", .PV, false⟩,
  ⟨105, "", "Powers, privileges, etc., of the Houses of Parliament and of the members and \
      committees thereof", .PV, false⟩,
  ⟨106, "", "Salaries and allowances of members. Legislative Procedure", .PV, false⟩,
  ⟨107, "", "Provisions as to introduction and passing of Bills", .PV, false⟩,
  ⟨108, "", "Joint sitting of both Houses in certain cases", .PV, false⟩,
  ⟨109, "", "Special procedure in respect of Money Bills", .PV, false⟩,
  ⟨110, "", "Definition of “Money Bills”", .PV, false⟩,
  ⟨111, "", "Assent to Bills. Procedure in Financial Matters", .PV, false⟩,
  ⟨112, "", "Annual financial statement", .PV, false⟩,
  ⟨113, "", "Procedure in Parliament with respect to estimates", .PV, false⟩,
  ⟨114, "", "Appropriation Bills", .PV, false⟩,
  ⟨115, "", "Supplementary, additional or excess grants", .PV, false⟩,
  ⟨116, "", "Votes on account, votes of credit and exceptional grants", .PV, false⟩,
  ⟨117, "", "Special provisions as to financial Bills. Procedure Generally", .PV, false⟩,
  ⟨118, "", "Rules of procedure", .PV, false⟩,
  ⟨119, "", "Regulation by law of procedure in Parliament in relation to financial business",
    .PV, false⟩,
  ⟨120, "", "Language to be used in Parliament", .PV, false⟩,
  ⟨121, "", "Restriction on discussion in Parliament", .PV, false⟩,
  ⟨122, "", "Courts not to inquire into proceedings of Parliament", .PV, false⟩,
  ⟨123, "", "Power of President to promulgate Ordinances during recess of Parliament", .PV, false⟩,
  ⟨124, "", "Establishment and constitution of the Supreme Court", .PV, false⟩,
  ⟨124, "A", "National Judicial Appointments Commission", .PV, false⟩,
  ⟨124, "B", "Functions of Commission", .PV, false⟩,
  ⟨124, "C", "Power of Parliament to make law", .PV, false⟩,
  ⟨125, "", "Salaries, etc., of Judges", .PV, false⟩,
  ⟨126, "", "Appointment of acting Chief Justice", .PV, false⟩,
  ⟨127, "", "Appointment of ad hoc Judges", .PV, false⟩,
  ⟨128, "", "Attendance of retired Judges at sittings of the Supreme Court", .PV, false⟩,
  ⟨129, "", "Supreme Court to be a court of record", .PV, false⟩,
  ⟨130, "", "Seat of Supreme Court", .PV, false⟩,
  ⟨131, "", "Original jurisdiction of the Supreme Court", .PV, false⟩,
  ⟨131, "A", "Exclusive jurisdiction of the Supreme Court in regard to questions as to \
      constitutional validity of Central laws", .PV, true⟩,
  ⟨132, "", "Appellate jurisdiction of the Supreme Court in appeals from High Courts in certain \
      cases", .PV, false⟩,
  ⟨133, "", "Appellate jurisdiction of the Supreme Court in appeals from High Courts in regard to \
      civil matters", .PV, false⟩,
  ⟨134, "", "Appellate jurisdiction of the Supreme Court in regard to criminal matters",
    .PV, false⟩,
  ⟨134, "A", "Certificate for appeal to the Supreme Court", .PV, false⟩,
  ⟨135, "", "Jurisdiction and powers of the Federal Court under existing law to be exercisable by \
      the Supreme Court", .PV, false⟩,
  ⟨136, "", "Special leave to appeal by the Supreme Court", .PV, false⟩,
  ⟨137, "", "Review of judgments or orders by the Supreme Court", .PV, false⟩,
  ⟨138, "", "Enlargement of the jurisdiction of the Supreme Court", .PV, false⟩,
  ⟨139, "", "Conferment on the Supreme Court of powers to issue certain writs", .PV, false⟩,
  ⟨139, "A", "Transfer of certain cases", .PV, false⟩,
  ⟨140, "", "Ancillary powers of the Supreme Court", .PV, false⟩,
  ⟨141, "", "Law declared by Supreme Court to be binding on all courts", .PV, false⟩,
  ⟨142, "", "Enforcement of decrees and orders of the Supreme Court and orders as to \
      discovery, etc",
    .PV, false⟩,
  ⟨143, "", "Power of the President to consult the Supreme Court", .PV, false⟩,
  ⟨144, "", "Civil and judicial authorities to act in aid of the Supreme Court", .PV, false⟩,
  ⟨144, "A", "Special provisions as to disposal of questions relating to constitutional validity \
      of laws", .PV, true⟩,
  ⟨145, "", "Rules of Court, etc", .PV, false⟩,
  ⟨146, "", "Officers and servants and the expenses of the Supreme Court", .PV, false⟩,
  ⟨147, "", "Interpretation", .PV, false⟩,
  ⟨148, "", "Comptroller and Auditor-General of India", .PV, false⟩,
  ⟨149, "", "Duties and powers of the Comptroller and Auditor-General", .PV, false⟩,
  ⟨150, "", "Form of accounts of the Union and of the States", .PV, false⟩,
  ⟨151, "", "Audit reports", .PV, false⟩,
  ⟨152, "", "Definition", .PVI, false⟩,
  ⟨153, "", "Governors of States", .PVI, false⟩,
  ⟨154, "", "Executive power of State", .PVI, false⟩,
  ⟨155, "", "Appointment of Governor", .PVI, false⟩,
  ⟨156, "", "Term of office of Governor", .PVI, false⟩,
  ⟨157, "", "Qualifications for appointment as Governor", .PVI, false⟩,
  ⟨158, "", "Conditions of Governor’s office", .PVI, false⟩,
  ⟨159, "", "Oath or affirmation by the Governor", .PVI, false⟩,
  ⟨160, "", "Discharge of the functions of the Governor in certain contingencies", .PVI, false⟩,
  ⟨161, "", "Power of Governor to grant pardons, etc., and to suspend, remit or commute sentences \
      in certain cases", .PVI, false⟩,
  ⟨162, "", "Extent of executive power of State. Council of Ministers", .PVI, false⟩,
  ⟨163, "", "Council of Ministers to aid and advise Governor", .PVI, false⟩,
  ⟨164, "", "Other provisions as to Ministers. The Advocate-General for the State", .PVI, false⟩,
  ⟨165, "", "Advocate-General for the State. Conduct of Government Business", .PVI, false⟩,
  ⟨166, "", "Conduct of business of the Government of a State", .PVI, false⟩,
  ⟨167, "", "Duties of Chief Minister as respects the furnishing of information to Governor, etc",
    .PVI, false⟩,
  ⟨168, "", "Constitution of Legislatures in States", .PVI, false⟩,
  ⟨169, "", "Abolition or creation of Legislative Councils in States", .PVI, false⟩,
  ⟨170, "", "Composition of the Legislative Assemblies", .PVI, false⟩,
  ⟨171, "", "Composition of the Legislative Councils", .PVI, false⟩,
  ⟨172, "", "Duration of State Legislatures", .PVI, false⟩,
  ⟨173, "", "Qualification for membership of the State Legislature", .PVI, false⟩,
  ⟨174, "", "Sessions of the State Legislature, prorogation and dissolution", .PVI, false⟩,
  ⟨175, "", "Right of Governor to address and send messages to the House or Houses", .PVI, false⟩,
  ⟨176, "", "Special address by the Governor", .PVI, false⟩,
  ⟨177, "", "Rights of Ministers and Advocate-General as respects the Houses. Officers of the \
      State Legislature", .PVI, false⟩,
  ⟨178, "", "The Speaker and Deputy Speaker of the Legislative Assembly", .PVI, false⟩,
  ⟨179, "", "Vacation and resignation of, and removal from, the offices of Speaker and Deputy \
      Speaker", .PVI, false⟩,
  ⟨180, "", "Power of the Deputy Speaker or other person to perform the duties of the office of, \
      or to act as, Speaker", .PVI, false⟩,
  ⟨181, "", "The Speaker or the Deputy Speaker not to preside while a resolution for his removal \
      from office is under consideration", .PVI, false⟩,
  ⟨182, "", "The Chairman and Deputy Chairman of the Legislative Council", .PVI, false⟩,
  ⟨183, "", "Vacation and resignation of, and removal from, the offices of Chairman and Deputy \
      Chairman", .PVI, false⟩,
  ⟨184, "", "Power of the Deputy Chairman or other person to perform the duties of the office of, \
      or to act as, Chairman", .PVI, false⟩,
  ⟨185, "", "The Chairman or the Deputy Chairman not to preside while a resolution for his removal \
      from office is under consideration", .PVI, false⟩,
  ⟨186, "", "Salaries and allowances of the Speaker and Deputy Speaker and the Chairman and Deputy \
      Chairman", .PVI, false⟩,
  ⟨187, "", "Secretariat of State Legislature. Conduct of Business", .PVI, false⟩,
  ⟨188, "", "Oath or affirmation by members", .PVI, false⟩,
  ⟨189, "", "Voting in Houses, power of Houses to act notwithstanding vacancies and quorum. \
      Disqualifications of Members", .PVI, false⟩,
  ⟨190, "", "Vacation of seats", .PVI, false⟩,
  ⟨191, "", "Disqualifications for membership", .PVI, false⟩,
  ⟨192, "", "Decision on questions as to disqualifications of members", .PVI, false⟩,
  ⟨193, "", "Penalty for sitting and voting before making oath or affirmation under article 188 or \
      when not qualified or when disqualified. Powers, privileges and immunities of State \
      Legislatures and their Members", .PVI, false⟩,
  ⟨194, "", "Powers, privileges, etc., of the Houses of Legislatures and of the members and \
      committees thereof", .PVI, false⟩,
  ⟨195, "", "Salaries and allowances of members. Legislative Procedure", .PVI, false⟩,
  ⟨196, "", "Provisions as to introduction and passing of Bills", .PVI, false⟩,
  ⟨197, "", "Restriction on powers of Legislative Council as to Bills other than Money Bills",
    .PVI, false⟩,
  ⟨198, "", "Special procedure in respect of Money Bills", .PVI, false⟩,
  ⟨199, "", "Definition of “Money Bills”", .PVI, false⟩,
  ⟨200, "", "Assent to Bills", .PVI, false⟩,
  ⟨201, "", "Bills reserved for consideration. Procedure in Financial Matters", .PVI, false⟩,
  ⟨202, "", "Annual financial statement", .PVI, false⟩,
  ⟨203, "", "Procedure in Legislature with respect to estimates", .PVI, false⟩,
  ⟨204, "", "Appropriation Bills", .PVI, false⟩,
  ⟨205, "", "Supplementary, additional or excess grants", .PVI, false⟩,
  ⟨206, "", "Votes on account, votes of credit and exceptional grants", .PVI, false⟩,
  ⟨207, "", "Special provisions as to financial Bills. Procedure Generally", .PVI, false⟩,
  ⟨208, "", "Rules of procedure", .PVI, false⟩,
  ⟨209, "", "Regulation by law of procedure in the Legislature of the State in relation to \
      financial business", .PVI, false⟩,
  ⟨210, "", "Language to be used in the Legislature", .PVI, false⟩,
  ⟨211, "", "Restriction on discussion in the Legislature", .PVI, false⟩,
  ⟨212, "", "Courts not to inquire into proceedings of the Legislature", .PVI, false⟩,
  ⟨213, "", "Power of Governor to promulgate Ordinances during recess of Legislature", .PVI, false⟩,
  ⟨214, "", "High Courts for States", .PVI, false⟩,
  ⟨215, "", "High Courts to be courts of record", .PVI, false⟩,
  ⟨216, "", "Constitution of High Courts", .PVI, false⟩,
  ⟨217, "", "Appointment and conditions of the office of a Judge of a High Court", .PVI, false⟩,
  ⟨218, "", "Application of certain provisions relating to Supreme Court to High Courts",
    .PVI, false⟩,
  ⟨219, "", "Oath or affirmation by Judges of High Courts", .PVI, false⟩,
  ⟨220, "", "Restriction on practice after being a permanent Judge", .PVI, false⟩,
  ⟨221, "", "Salaries, etc., of Judges", .PVI, false⟩,
  ⟨222, "", "Transfer of a Judge from one High Court to another", .PVI, false⟩,
  ⟨223, "", "Appointment of acting Chief Justice", .PVI, false⟩,
  ⟨224, "", "Appointment of additional and acting Judges", .PVI, false⟩,
  ⟨224, "A", "Appointment of retired Judges at sittings of High Courts", .PVI, false⟩,
  ⟨225, "", "Jurisdiction of existing High Courts", .PVI, false⟩,
  ⟨226, "", "Power of High Courts to issue certain writs", .PVI, false⟩,
  ⟨226, "A", "Constitutional validity of Central laws not to be considered in proceedings under \
      article 226", .PVI, true⟩,
  ⟨227, "", "Power of superintendence over all courts by the High Court", .PVI, false⟩,
  ⟨228, "", "Transfer of certain cases to High Court", .PVI, false⟩,
  ⟨228, "A", "Special provisions as to disposal of questions relating to constitutional validity \
      of State laws", .PVI, true⟩,
  ⟨229, "", "Officers and servants and the expenses of High Courts", .PVI, false⟩,
  ⟨230, "", "Extension of jurisdiction of High Courts to Union territories", .PVI, false⟩,
  ⟨231, "", "Establishment of a common High Court for two or more States", .PVI, false⟩,
  ⟨232, "", "Articles 230, 231 and 232 substituted by articles 230 and 231]", .PVI, false⟩,
  ⟨233, "", "Appointment of district judges", .PVI, false⟩,
  ⟨233, "A", "Validation of appointments of, and judgments, etc., delivered by, certain district \
      judges", .PVI, false⟩,
  ⟨234, "", "Recruitment of persons other than district judges to the judicial service",
    .PVI, false⟩,
  ⟨235, "", "Control over subordinate courts", .PVI, false⟩,
  ⟨236, "", "Interpretation", .PVI, false⟩,
  ⟨237, "", "Application of the provisions of this Chapter to certain class or classes of \
      magistrates", .PVI, false⟩,
  ⟨238, "", "", .PVII, true⟩,
  ⟨239, "", "Administration of Union territories", .PVIII, false⟩,
  ⟨239, "A", "Creation of local Legislatures or Council of Ministers or both for certain Union \
      territories", .PVIII, false⟩,
  ⟨239, "AA", "Special provisions with respect to Delhi", .PVIII, false⟩,
  ⟨239, "AB", "Provision in case of failure of constitutional machinery", .PVIII, false⟩,
  ⟨239, "B", "Power of administrator to promulgate Ordinances during recess of Legislature",
    .PVIII, false⟩,
  ⟨240, "", "Power of President to make regulations for certain Union territories", .PVIII, false⟩,
  ⟨241, "", "High Courts for Union territories", .PVIII, false⟩,
  ⟨242, "", "Coorg", .PVIII, true⟩,
  ⟨243, "", "Definitions", .PIX, false⟩,
  ⟨243, "A", "Gram Sabha", .PIX, false⟩,
  ⟨243, "B", "Constitution of Panchayats", .PIX, false⟩,
  ⟨243, "C", "Composition of Panchayats", .PIX, false⟩,
  ⟨243, "D", "Reservation of seats", .PIX, false⟩,
  ⟨243, "E", "Duration of Panchayats, etc", .PIX, false⟩,
  ⟨243, "F", "Disqualifications for membership", .PIX, false⟩,
  ⟨243, "G", "Powers, authority and responsibilities of Panchayats", .PIX, false⟩,
  ⟨243, "H", "Powers to impose taxes by, and Funds of, the Panchayats", .PIX, false⟩,
  ⟨243, "I", "Constitution of Finance Commission to review financial position", .PIX, false⟩,
  ⟨243, "J", "Audit of accounts of Panchayats", .PIX, false⟩,
  ⟨243, "K", "Elections to the Panchayats", .PIX, false⟩,
  ⟨243, "L", "Application to Union territories", .PIX, false⟩,
  ⟨243, "M", "Part not to apply to certain areas", .PIX, false⟩,
  ⟨243, "N", "Continuance of existing laws and Panchayats", .PIX, false⟩,
  ⟨243, "O", "Bar to interference by courts in electoral matters", .PIX, false⟩,
  ⟨243, "P", "Definitions", .PIXA, false⟩,
  ⟨243, "Q", "Constitution of Municipalities", .PIXA, false⟩,
  ⟨243, "R", "Composition of Municipalities", .PIXA, false⟩,
  ⟨243, "S", "Constitution and composition of Wards Committees, etc", .PIXA, false⟩,
  ⟨243, "T", "Reservation of seats", .PIXA, false⟩,
  ⟨243, "U", "Duration of Municipalities, etc", .PIXA, false⟩,
  ⟨243, "V", "Disqualifications for membership", .PIXA, false⟩,
  ⟨243, "W", "Powers, authority and responsibilities of Municipalities, etc", .PIXA, false⟩,
  ⟨243, "X", "Power to impose taxes by, and Funds of, the Municipalities", .PIXA, false⟩,
  ⟨243, "Y", "Finance Commission", .PIXA, false⟩,
  ⟨243, "Z", "Audit of accounts of Municipalities", .PIXA, false⟩,
  ⟨243, "ZA", "Elections to the Municipalities", .PIXA, false⟩,
  ⟨243, "ZB", "Application to Union territories", .PIXA, false⟩,
  ⟨243, "ZC", "Part not to apply to certain areas", .PIXA, false⟩,
  ⟨243, "ZD", "Committee for district planning", .PIXA, false⟩,
  ⟨243, "ZE", "Committee for Metropolitan planning", .PIXA, false⟩,
  ⟨243, "ZF", "Continuance of existing laws and Municipalities", .PIXA, false⟩,
  ⟨243, "ZG", "Bar to interference by courts in electoral matters", .PIXA, false⟩,
  ⟨243, "ZH", "Definitions", .PIXB, false⟩,
  ⟨243, "ZJ", "Number and term of members of board and its office bearers", .PIXB, false⟩,
  ⟨243, "ZK", "Election of members of board", .PIXB, false⟩,
  ⟨243, "ZL", "Supersession and suspension of board and interim management", .PIXB, false⟩,
  ⟨243, "ZM", "Audit of accounts of co-operative societies", .PIXB, false⟩,
  ⟨243, "ZN", "Convening of general body meetings", .PIXB, false⟩,
  ⟨243, "ZP", "Returns", .PIXB, false⟩,
  ⟨243, "ZQ", "Offences and penalties", .PIXB, false⟩,
  ⟨243, "ZR", "Application to multi-State co-operative societies", .PIXB, false⟩,
  ⟨243, "ZS", "Application to Union territories", .PIXB, false⟩,
  ⟨243, "ZT", "Continuance of existing laws", .PIXB, false⟩,
  ⟨244, "", "Administration of Scheduled Areas and Tribal Areas", .PX, false⟩,
  ⟨244, "A", "Formation of an autonomous State comprising certain tribal areas in Assam and \
      creation of local Legislature or Council of Ministers or both therefor", .PX, false⟩,
  ⟨245, "", "Extent of laws made by Parliament and by the Legislatures of States", .PXI, false⟩,
  ⟨246, "", "Subject-matter of laws made by Parliament and by the Legislatures of States",
    .PXI, false⟩,
  ⟨246, "A", "Special provision with respect to goods and services tax", .PXI, false⟩,
  ⟨247, "", "Power of Parliament to provide for the establishment of certain additional courts",
    .PXI, false⟩,
  ⟨248, "", "Residuary powers of legislation", .PXI, false⟩,
  ⟨249, "", "Power of Parliament to legislate with respect to a matter in the State List in the \
      national interest", .PXI, false⟩,
  ⟨250, "", "Power of Parliament to legislate with respect to any matter in the State List if a \
      Proclamation of Emergency is in operation", .PXI, false⟩,
  ⟨251, "", "Inconsistency between laws made by Parliament under articles 249 and 250 and laws \
      made by the Legislatures of States", .PXI, false⟩,
  ⟨252, "", "Power of Parliament to legislate for two or more States by consent and adoption of \
      such legislation by any other State", .PXI, false⟩,
  ⟨253, "", "Legislation for giving effect to international agreements", .PXI, false⟩,
  ⟨254, "", "Inconsistency between laws made by Parliament and laws made by the Legislatures of \
      States", .PXI, false⟩,
  ⟨255, "", "Requirements as to recommendations and previous sanctions to be regarded as matters \
      of procedure only", .PXI, false⟩,
  ⟨256, "", "Obligation of States and the Union", .PXI, false⟩,
  ⟨257, "", "Control of the Union over States in certain cases", .PXI, false⟩,
  ⟨257, "A", "Assistance to States by deployment of armed forces or other forces of the Union",
    .PXI, true⟩,
  ⟨258, "", "Power of the Union to confer powers, etc., on States in certain cases", .PXI, false⟩,
  ⟨258, "A", "Power of the States to entrust functions to the Union", .PXI, false⟩,
  ⟨259, "", "Armed Forces in States in Part B of the First Schedule", .PXI, true⟩,
  ⟨260, "", "Jurisdiction of the Union in relation to territories outside India", .PXI, false⟩,
  ⟨261, "", "Public acts, records and judicial proceedings. Disputes relating to Waters",
    .PXI, false⟩,
  ⟨262, "", "Adjudication of disputes relating to waters of inter-State rivers or river valleys. \
      Co-ordination between States", .PXI, false⟩,
  ⟨263, "", "Provisions with respect to an inter-State Council", .PXI, false⟩,
  ⟨264, "", "Interpretation", .PXII, false⟩,
  ⟨265, "", "Taxes not to be imposed save by authority of law", .PXII, false⟩,
  ⟨266, "", "Consolidated Funds and public accounts of India and of the States", .PXII, false⟩,
  ⟨267, "", "Contingency Fund. Distribution of Revenues between the Union and the States",
    .PXII, false⟩,
  ⟨268, "", "Duties levied by the Union but collected and appropriated by the States",
    .PXII, false⟩,
  ⟨268, "A", "Service tax levied by Union and collected by the Union and the States", .PXII, true⟩,
  ⟨269, "", "Taxes levied and collected by the Union but assigned to the States", .PXII, false⟩,
  ⟨269, "A", "Levy and collection of goods and services tax in course of inter- State trade or \
      commerce", .PXII, false⟩,
  ⟨270, "", "Taxes levied and distributed between the Union and the States", .PXII, false⟩,
  ⟨271, "", "Surcharge on certain duties and taxes for purposes of the Union", .PXII, false⟩,
  ⟨272, "", "Taxes which are levied and collected by the Union and may be distributed between the \
      Union and the States", .PXII, true⟩,
  ⟨273, "", "Grants in lieu of export duty on jute and jute products", .PXII, false⟩,
  ⟨274, "", "Prior recommendation of President required to Bills affecting taxation in which \
      States are interested", .PXII, false⟩,
  ⟨275, "", "Grants from the Union to certain States", .PXII, false⟩,
  ⟨276, "", "Taxes on professions, trades, callings and employments", .PXII, false⟩,
  ⟨277, "", "Savings", .PXII, false⟩,
  ⟨278, "", "Agreement with States in Part B of the First Schedule with regard to certain \
      financial matters", .PXII, true⟩,
  ⟨279, "", "Calculation of “net proceeds”, etc", .PXII, false⟩,
  ⟨279, "A", "Goods and Services Tax Council", .PXII, false⟩,
  ⟨280, "", "Finance Commission", .PXII, false⟩,
  ⟨281, "", "Recommendations of the Finance Commission. Miscellaneous Financial Provisions",
    .PXII, false⟩,
  ⟨282, "", "Expenditure defrayable by the Union or a State out of its revenues", .PXII, false⟩,
  ⟨283, "", "Custody, etc., of Consolidated Funds, Contingency Funds and moneys credited to the \
      public accounts", .PXII, false⟩,
  ⟨284, "", "Custody of suitors’ deposits and other moneys received by public servants and courts",
    .PXII, false⟩,
  ⟨285, "", "Exemption of property of the Union from State taxation", .PXII, false⟩,
  ⟨286, "", "Restrictions as to imposition of tax on the sale or purchase of goods", .PXII, false⟩,
  ⟨287, "", "Exemption from taxes on electricity", .PXII, false⟩,
  ⟨288, "", "Exemption from taxation by States in respect of water or electricity in certain cases",
    .PXII, false⟩,
  ⟨289, "", "Exemption of property and income of a State from Union taxation", .PXII, false⟩,
  ⟨290, "", "Adjustment in respect of certain expenses and pensions", .PXII, false⟩,
  ⟨290, "A", "Annual payment to certain Devaswom Funds", .PXII, false⟩,
  ⟨291, "", "Privy purse sums of Rulers", .PXII, true⟩,
  ⟨292, "", "Borrowing by the Government of India", .PXII, false⟩,
  ⟨293, "", "Borrowing by States", .PXII, false⟩,
  ⟨294, "", "Succession to property, assets, rights, liabilities and obligations in certain cases",
    .PXII, false⟩,
  ⟨295, "", "Succession to property, assets, rights, liabilities and obligations in other cases",
    .PXII, false⟩,
  ⟨296, "", "Property accruing by escheat or lapse or as bona vacantia", .PXII, false⟩,
  ⟨297, "", "Things of value within territorial waters or continental shelf and resources of the \
      exclusive economic zone to vest in the Union", .PXII, false⟩,
  ⟨298, "", "Power to carry on trade, etc", .PXII, false⟩,
  ⟨299, "", "Contracts", .PXII, false⟩,
  ⟨300, "", "Suits and proceedings", .PXII, false⟩,
  ⟨300, "A", "Persons not to be deprived of property save by authority of law", .PXII, false⟩,
  ⟨301, "", "Freedom of trade, commerce and intercourse", .PXIII, false⟩,
  ⟨302, "", "Power of Parliament to impose restrictions on trade, commerce and intercourse",
    .PXIII, false⟩,
  ⟨303, "", "Restrictions on the legislative powers of the Union and of the States with regard to \
      trade and commerce", .PXIII, false⟩,
  ⟨304, "", "Restrictions on trade, commerce and intercourse among States", .PXIII, false⟩,
  ⟨305, "", "Saving of existing laws and laws providing for State monopolies", .PXIII, false⟩,
  ⟨306, "", "Power of certain States in Part B of the First Schedule to impose restrictions on \
      trade and commerce", .PXIII, true⟩,
  ⟨307, "", "Appointment of authority for carrying out the purposes of articles 301 to 304",
    .PXIII, false⟩,
  ⟨308, "", "Interpretation", .PXIV, false⟩,
  ⟨309, "", "Recruitment and conditions of service of persons serving the Union or a State",
    .PXIV, false⟩,
  ⟨310, "", "Tenure of office of persons serving the Union or a State", .PXIV, false⟩,
  ⟨311, "", "Dismissal, removal or reduction in rank of persons employed in civil capacities under \
      the Union or a State", .PXIV, false⟩,
  ⟨312, "", "All-India services", .PXIV, false⟩,
  ⟨312, "A", "Power of Parliament to vary or revoke conditions of service of officers of certain \
      services", .PXIV, false⟩,
  ⟨313, "", "Transitional provisions", .PXIV, false⟩,
  ⟨314, "", "Provision for protection of existing officers of certain services", .PXIV, true⟩,
  ⟨315, "", "Public Service Commissions for the Union and for the States", .PXIV, false⟩,
  ⟨316, "", "Appointment and term of office of members", .PXIV, false⟩,
  ⟨317, "", "Removal and suspension of a member of a Public Service Commission", .PXIV, false⟩,
  ⟨318, "", "Power to make regulations as to conditions of service of members and staff of the \
      Commission", .PXIV, false⟩,
  ⟨319, "", "Prohibition as to the holding of offices by members of Commission on ceasing to be \
      such members", .PXIV, false⟩,
  ⟨320, "", "Functions of Public Service Commissions", .PXIV, false⟩,
  ⟨321, "", "Power to extend functions of Public Service Commissions", .PXIV, false⟩,
  ⟨322, "", "Expenses of Public Service Commissions", .PXIV, false⟩,
  ⟨323, "", "Reports of Public Service Commissions", .PXIV, false⟩,
  ⟨323, "A", "Administrative tribunals", .PXIVA, false⟩,
  ⟨323, "B", "Tribunals for other matters", .PXIVA, false⟩,
  ⟨324, "", "Superintendence, direction and control of elections to be vested in an Election \
      Commission", .PXV, false⟩,
  ⟨325, "", "No person to be ineligible for inclusion in, or to claim to be included in a special, \
      electoral roll on grounds of religion, race, caste or sex", .PXV, false⟩,
  ⟨326, "", "Elections to the House of the People and to the Legislative Assemblies of States to \
      be on the basis of adult suffrage", .PXV, false⟩,
  ⟨327, "", "Power of Parliament to make provision with respect to elections to Legislatures",
    .PXV, false⟩,
  ⟨328, "", "Power of Legislature of a State to make provision with respect to elections to such \
      Legislature", .PXV, false⟩,
  ⟨329, "", "Bar to interference by courts in electoral matters", .PXV, false⟩,
  ⟨329, "A", "Special provision as to elections to Parliament in the case of Prime Minister and \
      Speaker", .PXV, true⟩,
  ⟨330, "", "Reservation of seats for Scheduled Castes and Scheduled Tribes in the House of the \
      People", .PXVI, false⟩,
  ⟨330, "A", "Reservation of seats for women in the House of the People", .PXVI, false⟩,
  ⟨331, "", "Representation of the Anglo-Indian community in the House of the People",
    .PXVI, false⟩,
  ⟨332, "", "Reservation of seats for Scheduled Castes and Scheduled Tribes in the Legislative \
      Assemblies of the States", .PXVI, false⟩,
  ⟨332, "A", "Reservation of seats for women in the Legislative Assemblies of the States",
    .PXVI, false⟩,
  ⟨333, "", "Representation of the Anglo-Indian community in the Legislative Assemblies of the \
      States", .PXVI, false⟩,
  ⟨334, "", "Reservation of seats and special representation to cease after certain period",
    .PXVI, false⟩,
  ⟨334, "A", "Reservation of seats for women take effect", .PXVI, false⟩,
  ⟨335, "", "Claims of Scheduled Castes and Scheduled Tribes to services and posts", .PXVI, false⟩,
  ⟨336, "", "Special provision for Anglo-Indian community in certain services", .PXVI, false⟩,
  ⟨337, "", "Special provision with respect to educational grants for the benefit of Anglo-Indian \
      Community", .PXVI, false⟩,
  ⟨338, "", "National Commission for Scheduled Castes", .PXVI, false⟩,
  ⟨338, "A", "National Commission for Scheduled Tribes", .PXVI, false⟩,
  ⟨338, "B", "National Commission for Backward Classes", .PXVI, false⟩,
  ⟨339, "", "Control of the Union over the administration of Scheduled Areas and the welfare of \
      Scheduled Tribes", .PXVI, false⟩,
  ⟨340, "", "Appointment of a Commission to investigate the conditions of backward classes",
    .PXVI, false⟩,
  ⟨341, "", "Scheduled Castes", .PXVI, false⟩,
  ⟨342, "", "Scheduled Tribes", .PXVI, false⟩,
  ⟨342, "A", "Socially and educationally backward classes", .PXVI, false⟩,
  ⟨343, "", "Official language of the Union", .PXVII, false⟩,
  ⟨344, "", "Commission and Committee of Parliament on official language", .PXVII, false⟩,
  ⟨345, "", "Official language or languages of a State", .PXVII, false⟩,
  ⟨346, "", "Official language for communication between one State and another or between a State \
      and the Union", .PXVII, false⟩,
  ⟨347, "", "Special provision relating to language spoken by a section of the population of a \
      State", .PXVII, false⟩,
  ⟨348, "", "Language to be used in the Supreme Court and in the High Courts and for Acts, Bills, \
      etc", .PXVII, false⟩,
  ⟨349, "", "Special procedure for enactment of certain laws relating to language", .PXVII, false⟩,
  ⟨350, "", "Language to be used in representations for redress of grievances", .PXVII, false⟩,
  ⟨350, "A", "Facilities for instruction in mother-tongue at primary stage", .PXVII, false⟩,
  ⟨350, "B", "Special Officer for linguistic minorities", .PXVII, false⟩,
  ⟨351, "", "Directive for development of the Hindi language", .PXVII, false⟩,
  ⟨352, "", "Proclamation of Emergency", .PXVIII, false⟩,
  ⟨353, "", "Effect of Proclamation of Emergency", .PXVIII, false⟩,
  ⟨354, "", "Application of provisions relating to distribution of revenues while a Proclamation \
      of Emergency is in operation", .PXVIII, false⟩,
  ⟨355, "", "Duty of the Union to protect States against external aggression and internal \
      disturbance", .PXVIII, false⟩,
  ⟨356, "", "Provisions in case of failure of constitutional machinery in States", .PXVIII, false⟩,
  ⟨357, "", "Exercise of legislative powers under Proclamation issued under article 356",
    .PXVIII, false⟩,
  ⟨358, "", "Suspension of provisions of article 19 during emergencies", .PXVIII, false⟩,
  ⟨359, "", "Suspension of the enforcement of the rights conferred by Part III during emergencies",
    .PXVIII, false⟩,
  ⟨359, "A", "Application of this Part to the State of Punjab", .PXVIII, true⟩,
  ⟨360, "", "Provisions as to financial emergency", .PXVIII, false⟩,
  ⟨361, "", "Protection of President and Governors and Rajpramukhs", .PXIX, false⟩,
  ⟨361, "A", "Protection of publication of proceedings of Parliament and State Legislatures",
    .PXIX, false⟩,
  ⟨361, "B", "Disqualification for appointment on remunerative political post", .PXIX, false⟩,
  ⟨362, "", "Rights and privileges of Rulers of Indian States", .PXIX, true⟩,
  ⟨363, "", "Bar to interference by courts in disputes arising out of certain treaties, \
      agreements, etc", .PXIX, false⟩,
  ⟨363, "A", "Recognition granted to Rulers of Indian States to cease and privy purses to be \
      abolished", .PXIX, false⟩,
  ⟨364, "", "Special provisions as to major ports and aerodromes", .PXIX, false⟩,
  ⟨365, "", "Effect of failure to comply with, or to give effect to, directions given by the Union",
    .PXIX, false⟩,
  ⟨366, "", "Definitions", .PXIX, false⟩,
  ⟨367, "", "Interpretation", .PXIX, false⟩,
  ⟨368, "", "Power of Parliament to amend the Constitution and procedure therefor", .PXX, false⟩,
  ⟨369, "", "Temporary power to Parliament to make laws with respect to certain matters in the \
      State List as if they were matters in the Concurrent List", .PXXI, false⟩,
  ⟨370, "", "Temporary provisions with respect to the State of Jammu and Kashmir", .PXXI, false⟩,
  ⟨371, "", "Special provision with respect to the States of Maharashtra and Gujarat",
    .PXXI, false⟩,
  ⟨371, "A", "Special provision with respect to the State of Nagaland", .PXXI, false⟩,
  ⟨371, "C", "Special provision with respect to the State of Manipur", .PXXI, false⟩,
  ⟨371, "D", "Special provisions with respect to the State of Andhra Pradesh or the State of \
      Telangana", .PXXI, false⟩,
  ⟨371, "E", "Establishment of Central University in Andhra Pradesh", .PXXI, false⟩,
  ⟨371, "F", "Special provisions with respect to the State of Sikkim", .PXXI, false⟩,
  ⟨371, "G", "Special provision with respect to the State of Mizoram", .PXXI, false⟩,
  ⟨371, "H", "Special provision with respect to the State of Arunachal Pradesh", .PXXI, false⟩,
  ⟨371, "I", "Special provision with respect to the State of Goa", .PXXI, false⟩,
  ⟨371, "J", "Special provisions with respect to the State of Karnataka", .PXXI, false⟩,
  ⟨372, "", "Continuance in force of existing laws and their adaptation", .PXXI, false⟩,
  ⟨372, "A", "Power of the President to adapt laws", .PXXI, false⟩,
  ⟨373, "", "Power of President to make order in respect of persons under preventive detention in \
      certain cases", .PXXI, false⟩,
  ⟨374, "", "Provisions as to Judges of the Federal Court and proceedings pending in the Federal \
      Court or before His Majesty in Council", .PXXI, false⟩,
  ⟨375, "", "Courts, authorities and officers to continue to function subject to the provisions of \
      the Constitution", .PXXI, false⟩,
  ⟨376, "", "Provisions as to Judges of High Courts", .PXXI, false⟩,
  ⟨377, "", "Provisions as to Comptroller and Auditor-General of India", .PXXI, false⟩,
  ⟨378, "", "Provisions as to Public Service Commissions", .PXXI, false⟩,
  ⟨378, "A", "Special provision as to duration of Andhra Pradesh Legislative Assembly",
    .PXXI, false⟩,
  ⟨379, "", "Provisions as to provisional Parliament and the Speaker and Deputy Speaker thereof",
    .PXXI, true⟩,
  ⟨380, "", "Provision as to President", .PXXI, true⟩,
  ⟨381, "", "Council of Ministers of the President", .PXXI, true⟩,
  ⟨382, "", "Provisions as to provisional Legislatures for States in Part A of the First Schedule",
    .PXXI, true⟩,
  ⟨383, "", "Provision as to Governors of Provinces", .PXXI, true⟩,
  ⟨384, "", "Council of Ministers of the Governors", .PXXI, true⟩,
  ⟨385, "", "Provision as to provisional Legislatures in States in Part B of the First Schedule",
    .PXXI, true⟩,
  ⟨386, "", "Council of Ministers for States in Part B of the First Schedule", .PXXI, true⟩,
  ⟨387, "", "Special provision as to determination of population for the purposes of certain \
      elections", .PXXI, true⟩,
  ⟨388, "", "Provisions as to the filling of casual vacancies in the provisional Parliament     \
      and         provisional     Legislatures    of the States", .PXXI, true⟩,
  ⟨389, "", "Provision as to Bills pending in the Dominion Legislatures and in the Legislatures of \
      Provinces and Indian States", .PXXI, true⟩,
  ⟨390, "", "Money received or raised or expenditure incurred between the commencement of the \
      Constitution and the 31st day of March, 1950", .PXXI, true⟩,
  ⟨391, "", "Power of the President to amend the First and Fourth Schedules in certain \
      contingencies", .PXXI, true⟩,
  ⟨392, "", "Power of the President to remove difficulties", .PXXI, false⟩,
  ⟨393, "", "Short title", .PXXII, false⟩,
  ⟨394, "", "Commencement", .PXXII, false⟩,
  ⟨394, "A", "Authoritative text in the Hindi language", .PXXII, false⟩,
  ⟨395, "", "Repeals", .PXXII, false⟩
]

/-- The twelve Schedules (number, subject). -/
def schedules : List (Nat × String) := [
  (1, "The States; the Union territories"),
  (2, "Emoluments, allowances, privileges of President, Governors, Speakers, Judges and the CAG"),
  (3, "Forms of Oaths or Affirmations"),
  (4, "Allocation of seats in the Council of States"),
  (5, "Administration and Control of Scheduled Areas and Scheduled Tribes"),
  (6, "Administration of Tribal Areas in Assam, Meghalaya, Tripura and Mizoram"),
  (7, "Union List, State List and Concurrent List"),
  (8, "Languages"),
  (9, "Validation of certain Acts and Regulations"),
  (10, "Provisions as to disqualification on ground of defection"),
  (11, "Powers, authority and responsibilities of Panchayats"),
  (12, "Powers, authority and responsibilities of Municipalities, etc.")
]

/-- The Preamble (as amended by the 42nd Amendment, 1976). -/
def preamble : String :=
  "WE, THE PEOPLE OF INDIA, having solemnly resolved to constitute India into a SOVEREIGN \
SOCIALIST SECULAR DEMOCRATIC REPUBLIC and to secure to all its citizens: JUSTICE, social, \
economic and political; LIBERTY of thought, expression, belief, faith and worship; EQUALITY \
of status and of opportunity; and to promote among them all FRATERNITY assuring the dignity \
of the individual and the unity and integrity of the Nation; IN OUR CONSTITUENT ASSEMBLY this \
twenty-sixth day of November, 1949, do HEREBY ADOPT, ENACT AND GIVE TO OURSELVES THIS CONSTITUTION."

/-! ## Checked facts about the data -/

/-- Entries are listed in strictly increasing `(number, suffix)` order. -/
def strictlySorted : List Entry → Bool
  | a :: b :: rest => (a.num < b.num || (a.num == b.num && decide (a.suffix.toList <
      b.suffix.toList)))
      && strictlySorted (b :: rest)
  | _ => true

/-- Every number 1..395 is present at least once: the numbering has no gaps. -/
def noGaps : Bool := (List.range 395).all fun n => entries.any fun e => e.num == n + 1

/-- Number of entries (including lettered and omitted articles). -/
def countIn (p : Part) : Nat := (entries.filter fun e => e.part == p).length

theorem entries_length : entries.length = 503 := by decide +kernel
theorem omitted_count : (entries.filter (·.omitted)).length = 34 := by decide +kernel
theorem active_count : (entries.filter (!·.omitted)).length = 469 := by decide +kernel
theorem entries_strictly_sorted : strictlySorted entries = true := by decide +kernel
theorem numbering_has_no_gaps : noGaps = true := by decide +kernel
theorem last_article : (entries.getLast?.map (·.num)) = some 395 := by decide +kernel
theorem twenty_six_parts : Part.all.length = 26 := by decide +kernel
theorem twelve_schedules : schedules.length = 12 := by decide +kernel
/-- Sizes of some Parts (counting lettered and omitted articles). -/
theorem part_III_size : countIn .PIII = 30 := by decide +kernel
theorem part_V_size : countIn .PV = 107 := by decide +kernel
theorem part_XX_size : countIn .PXX = 1 := by decide +kernel

/-- Part III (Fundamental Rights) is exactly Articles 12–35 (with their lettered variants). -/
theorem partIII_is_arts_12_to_35 :
    entries.all (fun e => (e.part == .PIII) == (decide (12 ≤ e.num) && decide (e.num ≤ 35))) = true
        := by
  decide +kernel

/-- Art. 368 is the only article of Part XX. -/
theorem part_XX_is_art_368 :
    (entries.filter fun e => e.part == .PXX).map (·.num) = [368] := by decide +kernel

/-- Parts of the Constitution deleted entirely: only Part VII. -/
theorem part_VII_all_omitted :
    (entries.filter fun e => e.part == .PVII).all (·.omitted) = true := by decide +kernel

end IndianConstitutionIndex
